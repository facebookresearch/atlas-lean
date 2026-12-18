/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroIdealUnitReduction

/-!
# Original units act on the actual invisible ideal by coefficient conjugation

The original two-sided ideal is stable under actual unit conjugation.
Its additive coefficient automorphism retains original multiplication
order. Square-zero products make invisible-unit conjugation trivial.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **Original unit conjugation is an actual additive ideal automorphism.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\). Original
unit values, inverses and ideal coefficients retain their native ring
meaning; all conjugation formulas preserve noncommutative multiplication order.

For original \(u\in R^\times\), the actual map is
\(a\mapsto uau^{-1}\) on \(I\). Its inverse uses the original unit inverse,
and its ideal membership uses the actual two-sided absorption laws.

Source: derived here.
-/
def unitIdealConjugation (u : Rˣ) : I ≃+ I where
  toFun a := ⟨(u.val * a.val) * u.inv,
    I.mul_mem_right u.inv (I.mul_mem_left u.val a.property)⟩
  invFun a := ⟨(u.inv * a.val) * u.val,
    I.mul_mem_right u.val (I.mul_mem_left u.inv a.property)⟩
  left_inv a := by apply Subtype.ext; simp [mul_assoc]
  right_inv a := by apply Subtype.ext; simp [mul_assoc]
  map_add' a b := by
    apply Subtype.ext
    change (u.val * (a.val + b.val)) * u.inv =
      (u.val * a.val) * u.inv + (u.val * b.val) * u.inv
    rw [mul_add, add_mul]

/-- **The actual ideal conjugation retains original coefficient values.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\). Original
unit values, inverses and ideal coefficients retain their native ring
meaning; all conjugation formulas preserve noncommutative multiplication order.

For original \(a\in I\), the native ideal subtype carrier is
exactly \((ua)u^{-1}\), with the original noncommutative factor order retained.

Source: derived here.
-/
theorem unitIdealConjugation_value (u : Rˣ) (a : I) :
    (unitIdealConjugation I u a).val = (u.val * a.val) * u.inv := rfl

/-- **Original unit composition retains the actual ideal-conjugation order.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\). Original
unit values, inverses and ideal coefficients retain their native ring
meaning; all conjugation formulas preserve noncommutative multiplication order.

For original \(u,v\in R^\times\), conjugation by \(uv\) equals
conjugation by \(v\) followed by \(u\), on every original ideal coefficient.

Source: derived here.
-/
theorem unitIdealConjugation_mul (u v : Rˣ) :
    unitIdealConjugation I (u * v) =
      (unitIdealConjugation I v).trans (unitIdealConjugation I u) := by
  apply AddEquiv.ext
  intro a
  apply Subtype.ext
  simp [unitIdealConjugation, mul_assoc]

/-- **The original unit identity acts trivially on actual ideal coefficients.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\). Original
unit values, inverses and ideal coefficients retain their native ring
meaning; all conjugation formulas preserve noncommutative multiplication order.

For original \(a\in I\), conjugation by the native unit identity
returns the same original coefficient, with its ideal membership retained.

Source: derived here.
-/
theorem unitIdealConjugation_one : unitIdealConjugation I (1 : Rˣ) = AddEquiv.refl I := by
  apply AddEquiv.ext
  intro a
  apply Subtype.ext
  simp [unitIdealConjugation]

/-- **An original invisible unit acts trivially on an actual square-zero ideal.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\). Original
unit values, inverses and ideal coefficients retain their native ring
meaning; all conjugation formulas preserve noncommutative multiplication order.

If original \(u\) reduces to identity and all original products in \(I\) vanish,
then \(u-1\in I\) gives \(ua=au=a\) for \(a\in I\).
Thus the actual ideal conjugation is identity without an expected-action premise.

Source: derived here.
-/
theorem unitIdealConjugation_invisible
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (u : Rˣ) (hu : idealUnitReduction I u = 1) :
    unitIdealConjugation I u = AddEquiv.refl I := by
  have hi := (idealUnitReduction_one_iff I u).mp hu
  apply AddEquiv.ext
  intro a
  apply Subtype.ext
  have hl := hI (u.val - 1) hi a.val a.property
  have hr := hI a.val a.property (u.val - 1) hi
  have hleft : u.val * a.val = a.val := by
    have hmul : (u.val - 1) * a.val = u.val * a.val - a.val := by noncomm_ring
    rw [hmul, sub_eq_zero] at hl
    exact hl
  have hright : a.val * u.val = a.val := by
    have hmul : a.val * (u.val - 1) = a.val * u.val - a.val := by noncomm_ring
    rw [hmul, sub_eq_zero] at hr
    exact hr
  change (u.val * a.val) * u.inv = a.val
  calc
    (u.val * a.val) * u.inv = (a.val * u.val) * u.inv := by rw [hleft, hright]
    _ = a.val := by rw [mul_assoc, u.val_inv, mul_one]

/-- **The actual square-zero ideal action is independent of original unit lifts.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\). Original
unit values, inverses and ideal coefficients retain their native ring
meaning; all conjugation formulas preserve noncommutative multiplication order.

If original \(u,v\) have equal native unit reductions, then
\(v^{-1}u\) is invisible. Its trivial conjugation makes the original
ideal coefficient actions of \(u\) and \(v\) equal.

Source: derived here.
-/
theorem unitIdealConjugation_equal_reduction
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (u v : Rˣ) (h : idealUnitReduction I u = idealUnitReduction I v) :
    unitIdealConjugation I u = unitIdealConjugation I v := by
  let w : Rˣ := v⁻¹ * u
  have hw : idealUnitReduction I w = 1 := by
    dsimp [w]
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have huv : u = v * w := by simp [w, mul_assoc]
  rw [huv, unitIdealConjugation_mul, unitIdealConjugation_invisible I hI w hw] <;> rfl

end MathlibExt.SquareZeroBoundary
