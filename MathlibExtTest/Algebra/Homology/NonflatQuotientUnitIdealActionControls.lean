/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatLeftMatrixActionRepresentation

/-!
# The actual quotient unit acts nontrivially on the original nonflat invisible ideal

An original left E11 coefficient times the selected right2E12
defect is invisible. The original swap unit conjugates it to a
different coefficient, giving a genuine nontrivial quotient-unit action
on the square-zero ideal of the nonflat integral two-action module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatQuotientUnitAction

open CategoryTheory CategoryTheory.Limits MathlibExt.SquareZeroBoundary
open MathlibExt.BoundaryObservation MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.NonflatSquareZeroIdeal
open MathlibExtTest.NonflatLeftMatrixAction

local notation "I" => boundaryInvisibleIdeal restrictedScaledFamily (H.obj X)
local notation "V" => (H.obj X).V

/-- **The original selected integral defect belongs to its actual invisible ideal.**
Use the original integral two-action module \(H(X)\), computed scaled
natural defect \(H(2E_{12})\), and native invisible ideal \(I\). Original
unit, matrix and ideal coefficient values retain their noncommutative order.

The actual family component is \(H(2E_{12})\), so its original
End element lies in \(I\) by the native defect kernel and quotient conditions.

Source: derived here.
-/
theorem selectedDefect_invisible : MathlibExtTest.NonflatScalarBoundaryUnit.alpha ∈ I := by
  have h := originalDefect_mem_invisibleIdeal restrictedScaledFamily (H.obj X)
  simpa only [restrictedScaledFamily_component] using h

/-- **The original left-row coefficient times the selected defect is an actual ideal element.**
Use the original integral two-action module \(H(X)\), computed scaled
natural defect \(H(2E_{12})\), and native invisible ideal \(I\). Original
unit, matrix and ideal coefficient values retain their noncommutative order.

Let \(b=L_{E_{11}}H(2E_{12})\) in the original End ring.
The actual two-sided ideal absorbs this original coefficient product,
retaining both monoid actions and the nonflat integral module.

Source: derived here.
-/
def rowInvisibleCoefficient : I :=
  ⟨leftMatrixEnd (Matrix.stdBasisMatrix 0 0 1) * MathlibExtTest.NonflatScalarBoundaryUnit.alpha,
    I.mul_mem_left _ selectedDefect_invisible⟩

/-- **The original integral invisible ideal has zero products.**
Use the original integral two-action module \(H(X)\), computed scaled
natural defect \(H(2E_{12})\), and native invisible ideal \(I\). Original
unit, matrix and ideal coefficient values retain their noncommutative order.

The actual restricted scaled defect is square-zero, so every original
pair of coefficients in \(I\) has zero product, with their native End order retained.

Source: derived here.
-/
theorem original_ideal_products_zero :
    ∀ a : End (H.obj X), a ∈ I → ∀ b : End (H.obj X), b ∈ I → a * b = 0 :=
  fun a ha b hb => squareZero_boundaryInvisible_product restrictedScaledFamily (H.obj X)
    restrictedScaledFamily_square_zero ⟨a, ha⟩ ⟨b, hb⟩

/-- **The original swap unit acts nontrivially on the actual invisible coefficient.**
Use the original integral two-action module \(H(X)\), computed scaled
natural defect \(H(2E_{12})\), and native invisible ideal \(I\). Original
unit, matrix and ideal coefficient values retain their noncommutative order.

At the original matrix unit, \(b(1)=E_{11}(2E_{12})\ne0\), whereas
its original swap conjugate has value \(E_{22}(2E_{12})=0\).
Thus actual unit conjugation on \(I\) is nontrivial, without a representation outcome premise.

Source: derived here.
-/
theorem swap_conjugation_nontrivial :
    unitIdealConjugation I swapActionUnit rowInvisibleCoefficient ≠ rowInvisibleCoefficient := by
  intro h
  have hv := congrArg (fun a : I => a.val.asHom.hom (1 : S)) h
  let s : S := Matrix.stdBasisMatrix 0 1 1 + Matrix.stdBasisMatrix 1 0 1
  let t : S := Matrix.stdBasisMatrix 0 0 1
  change s * (t * ((s * 1) * p)) = t * (1 * p) at hv
  have hvalue : s * (t * (s * p)) = t * p := by
    simpa only [mul_one, one_mul] using hv
  exact (by decide : s * (t * (s * p)) ≠ t * p) hvalue

/-- **The actual quotient unit has the same nontrivial original ideal action.**
Use the original integral two-action module \(H(X)\), computed scaled
natural defect \(H(2E_{12})\), and native invisible ideal \(I\). Original
unit, matrix and ideal coefficient values retain their noncommutative order.

The native quotient reduction of the original swap unit acts on
\(b\in I\) by this same original conjugation, independent of unit-lift choice.
It remains nontrivial on the original nonflat two-action coefficient.

Source: derived here.
-/
theorem quotient_swap_action_nontrivial :
    quotientUnitIdealAction I original_ideal_products_zero
      (idealUnitReduction I swapActionUnit) rowInvisibleCoefficient ≠ rowInvisibleCoefficient := by
  rw [quotientUnitIdealAction_reduction]
  exact swap_conjugation_nontrivial

/-- **The original nonflat quotient-unit action retains the genuine tensor obstruction.**
Use the original integral two-action module \(H(X)\), computed scaled
natural defect \(H(2E_{12})\), and native invisible ideal \(I\). Original
unit, matrix and ideal coefficient values retain their noncommutative order.

Integer-four multiplication is injective, but tensoring that original
map with \(V=(H(X)).V\) is not. The same original integral action has a
nontrivial actual quotient-unit action on its computed square-zero invisible ideal.

Source: derived here.
-/
theorem genuine_nonflat_quotient_unit_action :
    Function.Injective ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) ∧
      quotientUnitIdealAction I original_ideal_products_zero
        (idealUnitReduction I swapActionUnit) rowInvisibleCoefficient ≠ rowInvisibleCoefficient :=
  ⟨integer_four_injective, integer_four_tensor_not_injective, quotient_swap_action_nontrivial⟩

end MathlibExtTest.NonflatQuotientUnitAction
