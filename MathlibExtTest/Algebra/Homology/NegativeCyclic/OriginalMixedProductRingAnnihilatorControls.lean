/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalMixedKernelScalarLinearity
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Genuine original mixed-kernel annihilators over a product coefficient ring

Take the commutative ring $k=(\mathbb Z/6)\times\mathbb Z$.
The actual original mixed-model coefficient $(3,0)$ gives a nonzero
native comparison-kernel class. The ring scalar $(2,1)$ annihilates that
class, while it does not annihilate the original class with coefficient
$(0,1)$. Both assertions use the exact original coefficient annihilator.

This is the same actual direct-sum shift mixed construction, with its
earned completion, original finite-prefix charts, and native kernel map.
No new model or supplied nonzero kernel witness is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CochainComplex.NegativeCyclic

/-- **Actual nonzero torsion-side coefficient in the product ring.**

The coefficient $(3,0)$ is nonzero in $(\mathbb Z/6)\times\mathbb Z$.
It is an original coefficient of the same mixed model.

Source: derived here. -/
theorem originalMixedProductRing_torsion_coefficient_ne_zero :
    ((3 : ZMod 6), (0 : ℤ)) ≠ 0 := by
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

/-- **Genuine nonzero original mixed-kernel class over the product ring.**

The actual original native kernel class with coefficient $(3,0)$ is
nonzero by the coefficient nonvanishing theorem for the earned mixed model.

Source: derived here. -/
theorem originalMixedProductRing_kernel_torsion_ne_zero :
    directSumShiftOriginalKernelClass (ZMod 6 × ℤ) (3, 0) ≠ 0 :=
  directSumShiftOriginalKernelClass_ne_zero (ZMod 6 × ℤ) (3, 0)
    originalMixedProductRing_torsion_coefficient_ne_zero

/-- **Original ring scalar annihilates the genuine torsion-side kernel class.**

The scalar $(2,1)$ annihilates the original coefficient $(3,0)$, so it
annihilates the actual native mixed-model comparison-kernel class.

Source: derived here. -/
theorem originalMixedProductRing_scalar_torsion_zero :
    ((2 : ZMod 6), (1 : ℤ)) •
      directSumShiftOriginalKernelClass (ZMod 6 × ℤ) (3, 0) = 0 := by
  apply (directSumShiftOriginalKernelClass_smul_eq_zero_iff (ZMod 6 × ℤ)
    (2, 1) (3, 0)).2
  ext <;> norm_num

/-- **The same original ring scalar does not annihilate the integer-side kernel class.**

The scalar $(2,1)$ sends coefficient $(0,1)$ to $(0,1)\ne0$.
The exact earned kernel annihilator criterion therefore proves its action
on the actual original mixed-kernel class is nonzero.

Source: derived here. -/
theorem originalMixedProductRing_scalar_integer_ne_zero :
    ((2 : ZMod 6), (1 : ℤ)) •
      directSumShiftOriginalKernelClass (ZMod 6 × ℤ) (0, 1) ≠ 0 := by
  intro h
  have hc := (directSumShiftOriginalKernelClass_smul_eq_zero_iff (ZMod 6 × ℤ)
    (2, 1) (0, 1)).1 h
  have h₂ := congrArg Prod.snd hc
  norm_num at h₂

/-- **The same original ring scalar annihilates the actual negative-cyclic torsion class.**

Before the kernel inclusion, the original negative-cyclic $H^0$ class
with coefficient $(3,0)$ has the same annihilator $(2,1)$, by the earned
class-map scalar criterion.

Source: derived here. -/
theorem originalMixedProductRing_scalar_hc_torsion_zero :
    ((2 : ZMod 6), (1 : ℤ)) •
      directSumShiftOriginalCoefficientClass (ZMod 6 × ℤ) (3, 0) = 0 := by
  apply (directSumShiftOriginalCoefficientClass_smul_eq_zero_iff (ZMod 6 × ℤ)
    (2, 1) (3, 0)).2
  ext <;> norm_num

end CochainComplex.NegativeCyclic
