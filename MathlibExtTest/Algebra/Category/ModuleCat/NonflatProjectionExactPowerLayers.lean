/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomKernelPowerLayers
public import MathlibExt.CategoryTheory.Preadditive.EndHomRangePowerLayers
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatProjectionEndDeviationSupport

/-!
# Actual first projection layers and vanishing positive graded layers

The original nonflat module (ℤ/8)³ and its native idempotent projection are
retained. The actual identity-minus-projection Hom map is a nonzero element
of the first kernel, giving a nonzero first kernel-layer class. Every positive
kernel and range layer object vanishes because the original positive powers
are equal to the actual projection.

These conclusions concern the actual graded quotient objects and their
short exact layer sequences. They do not construct a splitting, replace the
operator family, or restate the original raw power support.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom MathlibExtTest.NonflatShiftEndCoimageSupport
open MathlibExtTest.NonflatProjectionEndDeviationSupport

namespace MathlibExtTest.NonflatProjectionExactPowerLayers

/-- **The original identity-minus-projection Hom map is killed by the projection.**
The actual equation is \((1_M-p.asHom)\gg p.asHom=0\).

**Context.** The original projection is idempotent in the native End
ring; categorical preadditive subtraction and its actual map are retained.

Source: derived here. -/
theorem complement_projection_zero :
    (𝟙 M - projectionEnd.asHom) ≫ projectionEnd.asHom = 0 := by
  rw [Preadditive.sub_comp, Category.id_comp]
  have hp := congrArg End.asHom projectionEnd_idempotent
  change projectionEnd.asHom ≫ projectionEnd.asHom = projectionEnd.asHom at hp
  rw [hp, sub_self]

/-- **The original complement gives an actual first-kernel witness.**
The element \(w=1_M-p.asHom\) lies in \(K_1\).

Source: derived here. -/
def complementFirstKernel : (postOperator M (projectionEnd ^ 1)).ker :=
  ⟨𝟙 M - projectionEnd.asHom, by
    rw [pow_one]
    exact complement_projection_zero⟩

/-- **The actual first kernel-layer class is the original complement class.**
The element \([w]\in K_1/K_0\) uses the original native layer quotient.

Source: derived here. -/
def complementFirstKernelClass : kernelLayerObject M projectionEnd 0 :=
  Submodule.Quotient.mk complementFirstKernel

/-- **The original first kernel-layer complement class is nonzero.**
One has \([w]\ne0\), since \(K_0\) is the actual identity-operator
kernel and the original projection differs from the identity.

**Context.** A quotient-zero class would force the original Hom
complement to vanish, contradicting the proved actual End inequality.

Source: derived here. -/
theorem complementFirstKernelClass_nonzero : complementFirstKernelClass ≠ 0 := by
  intro h
  have hk := Submodule.Quotient.mk_eq_zero.mp h
  change postOperator M (projectionEnd ^ 0) (𝟙 M - projectionEnd.asHom) = 0 at hk
  rw [pow_zero, postOperator_one] at hk
  have hp : 𝟙 M = projectionEnd.asHom := sub_eq_zero.mp hk
  apply projectionEnd_ne_one
  apply End.ext
  exact hp.symm

/-- **All actual positive kernel-layer module objects vanish.**
For every \(n\), \(K_{n+2}/K_{n+1}\) is the actual zero module object.

**Context.** Both original positive powers equal the actual projection.
Native quotient zero follows from actual next-kernel membership; no zero-object
factory or splitting premise is assumed.

Source: derived here. -/
theorem positive_kernelLayer_isZero (n : ℕ) :
    IsZero (kernelLayerObject M projectionEnd (n + 1)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext q
  obtain ⟨f, rfl⟩ := (kernelLayerSubmodule M projectionEnd (n + 1)).mkQ_surjective q
  change Submodule.Quotient.mk f = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change postOperator M (projectionEnd ^ (n + 1)) f = 0
  rw [projectionEnd_pow_succ]
  have hf := f.property
  change postOperator M (projectionEnd ^ ((n + 1) + 1)) f = 0 at hf
  rw [projectionEnd_pow_succ] at hf
  exact hf

/-- **All actual positive range-layer module objects vanish.**
For every \(n\), \(I_{n+1}/I_{n+2}\) is the actual zero module object.

**Context.** The original positive power ranges are equal because their
actual operators agree. Native quotient membership retains the original range witness.

Source: derived here. -/
theorem positive_rangeLayer_isZero (n : ℕ) :
    IsZero (rangeLayerObject M projectionEnd (n + 1)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext q
  obtain ⟨f, rfl⟩ := (rangeLayerSubmodule M projectionEnd (n + 1)).mkQ_surjective q
  change Submodule.Quotient.mk f = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (f : M ⟶ M) ∈ (postOperator M (projectionEnd ^ ((n + 1) + 1))).range
  rw [projectionEnd_pow_succ]
  have hf := f.property
  change (f : M ⟶ M) ∈ (postOperator M (projectionEnd ^ (n + 1))).range at hf
  rw [projectionEnd_pow_succ] at hf
  exact hf

/-- **The actual first kernel-layer sequence remains short exact.**
The original sequence \(K_1/K_0\to I_0\to I_1\) has its actual
nonzero complement class and is short exact.

**Context.** The short exactness is the general native graded-layer
result applied to the original projection, without invoking a splitting.

Source: derived here. -/
theorem original_first_kernelLayer_shortExact :
    (kernelLayerRangeSequence M projectionEnd 0).ShortExact :=
  kernelLayerRangeSequence_shortExact _ _

end MathlibExtTest.NonflatProjectionExactPowerLayers
