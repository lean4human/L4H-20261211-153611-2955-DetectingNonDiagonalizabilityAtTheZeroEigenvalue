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

private theorem diagonalizable_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ (P : (Matrix n n ℂ)ˣ) (d : n → ℂ),
      A * (P : Matrix n n ℂ) = (P : Matrix n n ℂ) * Matrix.diagonal d := by
  let U : Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary
  let M : Matrix n n ℂ := U
  let d : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hSpectral : A = M * Matrix.diagonal d * star M := calc
    A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal d) :=
      hA.spectral_theorem
    _ = M * Matrix.diagonal d * star M :=
      Unitary.conjStarAlgAut_apply U (Matrix.diagonal d)
  have hLeft : star M * M = 1 := Unitary.coe_star_mul_self U
  have hRight : M * star M = 1 := Unitary.coe_mul_star_self U
  have hMul : A * M = M * Matrix.diagonal d := calc
    A * M = (M * Matrix.diagonal d * star M) * M :=
      congrArg (fun B : Matrix n n ℂ => B * M) hSpectral
    _ = M * Matrix.diagonal d := by rw [mul_assoc, hLeft, mul_one]
  let P : (Matrix n n ℂ)ˣ := ⟨M, star M, hRight, hLeft⟩
  exact ⟨P, d, hMul⟩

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
    -- Infer the index, both instances, and the matrix from the frozen goal.
    refine @diagonalizable_of_isHermitian _ _ _ _ ?_
    exact adjacency_isHermitian F hqNat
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
