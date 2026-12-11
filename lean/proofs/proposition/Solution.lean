-- trureturing-ref: b5d3590b28b4f07397b20c4a9722aee94624b922
import Target
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Hermitian

open scoped Matrix MatrixGroups
open scoped D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
open D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro F _ _ hchar
  dsimp only
  intro hnondiagonalizable _hzero
  let : Fintype F := Fintype.ofFinite F
  let : Fintype (GroupPairs F) := Fintype.ofFinite (GroupPairs F)
  have hchar_ne : ringChar F ≠ 2 := by
    intro h
    rw [h] at hchar
    exact (Nat.not_even_iff_odd.mpr hchar) ⟨1, rfl⟩
  have hcard_mod_two : Fintype.card F % 2 = 1 :=
    FiniteField.odd_card_of_char_ne_two (F := F) hchar_ne
  have hresidue : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
    omega
  rcases hresidue with hq | hq
  · exfalso
    apply hnondiagonalizable
    have hqNat : Nat.card F % 4 = 1 := by
      simpa only [Nat.card_eq_fintype_card] using hq
    let A := adjacencyMatrix (generators F)
    have hHerm : A.IsHermitian := adjacency_isHermitian F hqNat
    -- Use the same inferred decidable equality as the frozen matrix units.
    let U := hHerm.eigenvectorUnitary
    let M : Matrix (GroupPairs F) (GroupPairs F) ℂ := U
    let d : GroupPairs F → ℂ := fun i => (hHerm.eigenvalues i : ℂ)
    have hA : A = M * Matrix.diagonal d * star M := hHerm.spectral_theorem
    have hleft : star M * M = 1 := Unitary.coe_star_mul_self U
    refine ⟨Unitary.toUnits U, d, ?_⟩
    change A * M = M * Matrix.diagonal d
    calc
      A * M = (M * Matrix.diagonal d * star M) * M := congrArg (fun N => N * M) hA
      _ = M * Matrix.diagonal d := by rw [mul_assoc, hleft, mul_one]
  · let chart : Option F ≃ ProjectiveLine F := coordinateEquiv
    obtain ⟨J, hz, hi⟩ := cayley_chain_family F hq (chart none, chart none)
    have hdim : 0 < Module.finrank ℂ (MeanZero (X := Option F) ℂ) :=
      (chain_parameter_finrank F).symm ▸ Fintype.card_pos
    let : Nontrivial (MeanZero (X := Option F) ℂ) :=
      Module.nontrivial_of_finrank_pos hdim
    obtain ⟨w, hw⟩ := exists_ne (0 : MeanZero (X := Option F) ℂ)
    let A := adjacencyMatrix (generators F)
    change ∃ u v : GroupPairs F → ℂ, v ≠ 0 ∧ A.mulVec u = v ∧ A.mulVec v = 0
    refine ⟨J w, A.mulVec (J w), ?_, rfl, LinearMap.congr_fun hz w⟩
    intro hv
    apply hw (hi ?_)
    simpa only [LinearMap.comp_apply, map_zero, Matrix.mulVecLin_apply, A] using hv
