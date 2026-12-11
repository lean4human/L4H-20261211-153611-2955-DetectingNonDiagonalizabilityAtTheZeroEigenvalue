import Mathlib

open scoped MatrixGroups

def wishpool_target_prop : Prop := by
  classical
  exact ∀ (F : Type) [Field F] [Finite F], Odd (ringChar F) →
    let G := PSL(2, F)
    let V := G × G
    letI : Fintype V := Fintype.ofFinite V
    let h : G :=
      (QuotientGroup.mk' (Subgroup.center (SL(2, F))))
        (Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F))
    let C : Set V := {c | ∃ x : G, IsConj h x ∧
      (c = (x, x⁻¹) ∨ c = (x, x ^ 2) ∨ c = ((x ^ 2)⁻¹, x⁻¹))}
    let A : Matrix V V ℂ := fun u v => if v * u⁻¹ ∈ C then 1 else 0
    let diagonalizable : Prop :=
      ∃ (P : (Matrix V V ℂ)ˣ) (d : V → ℂ),
        A * (P : Matrix V V ℂ) = (P : Matrix V V ℂ) * Matrix.diagonal d
    let hasZeroEigenvalue : Prop := ∃ v : V → ℂ, v ≠ 0 ∧ A.mulVec v = 0
    ¬ diagonalizable → hasZeroEigenvalue →
      ∃ u v : V → ℂ, v ≠ 0 ∧ A.mulVec u = v ∧ A.mulVec v = 0
