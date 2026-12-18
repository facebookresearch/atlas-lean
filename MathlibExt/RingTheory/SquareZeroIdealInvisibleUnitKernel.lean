/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SquareZeroIdealUnitReduction

/-!
# The actual invisible-unit kernel is the original additive square-zero ideal

For an actual ideal with zero pairwise products, native unit values
1+a and inverses1-a give the original reduction kernel. Its group
multiplication is original ideal addition, with no expected-group-isomorphism premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **The original additive ideal is the actual invisible-unit kernel.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\).
Original ideal coefficients form an additive group; Multiplicative
encodes that group without changing any original carrier values.

For actual \(I\) with \(ab=0\) for all original \(a,b\in I\), the native
equivalence sends \(a\mapsto1+a\) with inverse unit \(1-a\), and
\(u\mapsto u-1\). Its multiplication law is original coefficient addition.

Source: derived here.
-/
def squareZeroIdealKernelUnitsEquiv
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) :
    Multiplicative I ≃* (idealUnitReduction I).ker where
  toFun a := by
    let x : I := a.toAdd
    let u : Rˣ :=
      ⟨1 + x.val, 1 - x.val,
        by
          calc
            (1 + x.val) * (1 - x.val) = 1 - x.val * x.val := by noncomm_ring
            _ = 1 := by rw [hI x.val x.property x.val x.property, sub_zero],
        by
          calc
            (1 - x.val) * (1 + x.val) = 1 - x.val * x.val := by noncomm_ring
            _ = 1 := by rw [hI x.val x.property x.val x.property, sub_zero]⟩
    refine ⟨u, (idealUnitReduction_one_iff I u).mpr ?_⟩
    change (1 + x.val) - 1 ∈ I
    have hx : (1 + x.val) - 1 = x.val := by noncomm_ring
    rw [hx]
    exact x.property
  invFun u := Multiplicative.ofAdd
    ⟨u.val.val - 1, (idealUnitReduction_one_iff I u.val).mp u.property⟩
  left_inv a := by
    apply Subtype.ext
    change (1 + a.toAdd.val) - 1 = a.toAdd.val
    noncomm_ring
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    change 1 + (u.val.val - 1) = u.val.val
    noncomm_ring
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    change 1 + (a.toAdd.val + b.toAdd.val) = (1 + a.toAdd.val) * (1 + b.toAdd.val)
    calc
      1 + (a.toAdd.val + b.toAdd.val) =
          1 + a.toAdd.val + b.toAdd.val + a.toAdd.val * b.toAdd.val := by
        rw [hI a.toAdd.val a.toAdd.property b.toAdd.val b.toAdd.property, add_zero]
        noncomm_ring
      _ = (1 + a.toAdd.val) * (1 + b.toAdd.val) := by noncomm_ring

/-- **The invisible-unit kernel equivalence retains the original unit value.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\).
Original ideal coefficients form an additive group; Multiplicative
encodes that group without changing any original carrier values.

For original \(a\in I\), the actual native unit value is \(1+a\),
with its original ring coefficient and ideal membership retained.

Source: derived here.
-/
theorem squareZeroIdealKernelUnitsEquiv_value
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) (a : Multiplicative I) :
    (squareZeroIdealKernelUnitsEquiv I hI a).val.val = 1 + a.toAdd.val := rfl

/-- **The actual inverse equivalence retains the original invisible coefficient difference.**
Fix an arbitrary ring \(R\) and actual two-sided ideal \(I\).
Original ideal coefficients form an additive group; Multiplicative
encodes that group without changing any original carrier values.

For original \(u\) in the native reduction kernel, its ideal coefficient
is exactly \(u-1\), with the original unit value unchanged.

Source: derived here.
-/
theorem squareZeroIdealKernelUnitsEquiv_inverse_value
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (u : (idealUnitReduction I).ker) :
    ((squareZeroIdealKernelUnitsEquiv I hI).symm u).toAdd.val = u.val.val - 1 := rfl

end MathlibExt.SquareZeroBoundary
