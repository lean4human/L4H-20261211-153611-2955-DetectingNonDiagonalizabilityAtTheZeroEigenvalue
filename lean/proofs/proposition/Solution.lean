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
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype (GroupPairs F) := Fintype.ofFinite (GroupPairs F)
  have hchar_ne : ringChar F ≠ 2 := by omega
  have hodd : Odd (Fintype.card F) := by
    first
    | exact FiniteField.odd_card_of_char_ne_two hchar_ne
    | exact?
  have hresidue : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases hresidue with hq | hq
  · exfalso
    apply hnondiagonalizable
    letI : DecidableEq (GroupPairs F) := Classical.decEq (GroupPairs F)
    have hqNat : Nat.card F % 4 = 1 := by
      simpa only [Nat.card_eq_fintype_card] using hq
    obtain ⟨U, d, hA⟩ := adjacency_diagonalizable F hqNat
    let M : Matrix (GroupPairs F) (GroupPairs F) ℂ := U
    have hleft : star M * M = 1 := by
      first | exact U.property.1 | exact U.property.2
    have hright : M * star M = 1 := by
      first | exact U.property.2 | exact U.property.1
    have hAP : adjacencyMatrix (generators F) * M =
        M * Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [hA]
      change (M * Matrix.diagonal (fun i => (d i : ℂ)) * star M) * M = _
      rw [mul_assoc, hleft, mul_one]
    refine ⟨⟨M, star M, ?_, ?_⟩, fun i => (d i : ℂ), ?_⟩
    · calc
        _ = (1 : Matrix (GroupPairs F) (GroupPairs F) ℂ) := hright
        _ = _ := by
          ext i j
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · calc
        _ = (1 : Matrix (GroupPairs F) (GroupPairs F) ℂ) := hleft
        _ = _ := by
          ext i j
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    -- The three generator families give the frozen connection set, and
    -- adjacencyMatrix takes the indicator of v * u⁻¹ in that set at (u, v).
    · change adjacencyMatrix (generators F) * M = _
      rw [hAP] <;> congr 1 <;> ext i j <;> by_cases hij : i = j <;>
        simp [Matrix.diagonal_apply, hij]
  · let chart : Option F ≃ ProjectiveLine F := coordinateEquiv
    obtain ⟨J, hz, hi⟩ := cayley_chain_family F hq (chart none, chart none)
    have hdim : 0 < Module.finrank ℂ (MeanZero (X := Option F) ℂ) :=
      (chain_parameter_finrank F).symm ▸ Fintype.card_pos
    letI : Nontrivial (MeanZero (X := Option F) ℂ) :=
      Module.nontrivial_of_finrank_pos hdim
    obtain ⟨w, hw⟩ := exists_ne (0 : MeanZero (X := Option F) ℂ)
    let A := adjacencyMatrix (generators F)
    change ∃ u v : GroupPairs F → ℂ, v ≠ 0 ∧ A.mulVec u = v ∧ A.mulVec v = 0
    refine ⟨J w, A.mulVec (J w), ?_, rfl, LinearMap.congr_fun hz w⟩
    intro hv
    apply hw (hi ?_)
    simpa only [LinearMap.comp_apply, map_zero, Matrix.mulVecLin_apply, A] using hv
