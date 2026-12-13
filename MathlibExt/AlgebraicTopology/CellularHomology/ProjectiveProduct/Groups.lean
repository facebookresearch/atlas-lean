/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Incidence
public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Integral
public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.ModTwo
import Mathlib.Tactic

/-!
# The degreewise groups for two finite real projective factors
-/

public noncomputable section
namespace CellularHomology.ProjectiveProduct
variable (m n d : ℕ)

private def shiftFunctions {I J : Type} (A : Type) [AddCommGroup A] (e : I ≃ J) :
    (I → A) ≃+ (J → A) := (LinearEquiv.piCongrLeft' ℤ (fun _ : I => A) e).toAddEquiv

-- The interval of permissible first coordinates starts at max(0,d-n) and ends at min(m,d).
def diagonalCells : {ij : Fin (m + 1) × Fin (n + 1) // ij.1.val + ij.2.val = d} ≃
    Fin (min m d + 1 - (d - n)) where
  toFun z := ⟨z.val.1.val - (d - n), by
    have := z.val.1.isLt; have := z.val.2.isLt; have := z.property; omega⟩
  invFun k := ⟨(⟨k.val + (d - n), by have := k.isLt; omega⟩,
    ⟨d - (k.val + (d - n)), by have := k.isLt; omega⟩), by dsimp only; have := k.isLt; omega⟩
  left_inv z := by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp only
    all_goals have := z.val.1.isLt; have := z.val.2.isLt; have := z.property; omega
  right_inv k := by apply Fin.ext; dsimp only; omega

/-- **The mod-two Betti numbers count a truncated diagonal of the projective rectangle.**
For finite $\mathbb{RP}^m\times\mathbb{RP}^n$, both mod-two cellular groups in degree $d$ are
coordinate spaces of dimension $\max(0,1+\min(m,d)-\max(0,d-n))$, including degrees above
$m+n$.

Source: Derived here for the cellular groups posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280. -/
def modTwoRank (co : Bool) : (complex m n (ZMod 2) co).homology (if co then -(d : ℤ) else d) ≃+
    (Fin (min m d + 1 - (d - n)) → ZMod 2) :=
  (modTwo m n co d).trans (shiftFunctions _ (diagonalCells m n d))

-- Natural (nonnegated) degree formulas for both integral theories.
private def singleLabels (co : Bool) : Free m n co (if co then -(d : ℤ) else d) ≃
    {ij : Lone m × Lone n // ij.1.val.val + ij.2.val.val = d} :=
  Equiv.subtypeEquivRight fun ij => by cases co <;> simp [grade, weight] <;> omega

private def targetLabels (co : Bool) : Target m n co (if co then -(d : ℤ) else d) ≃
    {a : Arrow m n // start a + (if co then 1 else 0) = d} :=
  Equiv.subtypeEquivRight fun a => by
    cases co <;> simp [grade, dst, weight]
    omega

lemma integral_groups (co : Bool) :
    Nonempty ((complex m n ℤ co).homology (if co then -(d : ℤ) else d) ≃+
      ({ij : Lone m × Lone n // ij.1.val.val + ij.2.val.val = d} → ℤ) ×
      ({a : Arrow m n // start a + (if co then 1 else 0) = d} → ZMod 2)) :=
  ⟨(integral co _).trans ((shiftFunctions ℤ (singleLabels m n d co)).prodCongr
    (shiftFunctions (ZMod 2) (targetLabels m n d co)))⟩

end CellularHomology.ProjectiveProduct
