/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.KernelComparisonMonoObstruction
public import MathlibExt.CategoryTheory.Limits.CokernelComparisonEpiObstruction
public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisonArrow
public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientKernelRetract

/-!
# Actual native comparison failures reflect to larger coefficient retracts

For F◁G and original mono f, if F(f) fails mono then kernelComparison f F
fails epi. The actual native kernel-comparison arrow retract prevents the larger
G comparison from being epi. Dually, original epi f with F(f) failing epi
prevents larger G cokernel comparison mono. These statements use only actual
maps and original coefficient retracts, not expected kernels or comparison
isomorphism outcomes supplied as premises.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} (r : Retract F G)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

/-- **Actual failure of a smaller original mono image obstructs larger kernel-comparison epi.**
For original f mono, F(f) nonmono gives κker_F non-epi by the original
native zero-kernel characteristic. The actual coefficient kernel-comparison arrow
retract descends epi from G to F, hence κker_G cannot be epi. No
expected kernel-comparison failure or target preservation outcome is assumed.

Source: derived here.
-/
theorem not_epi_larger_kernelComparison_of_not_mono_map [Mono f] [HasKernel f]
    (hF : ¬ Mono (F.map f)) : ¬ Epi (kernelComparison f G) := by
  intro hG
  letI := hG
  have hκ : Epi (kernelComparison f F) :=
    MorphismProperty.of_retract (P := MorphismProperty.epimorphisms D)
      (coefficientKernelComparisonRetractArrow r f) (by infer_instance)
  exact not_epi_kernelComparison_of_not_mono_map F f hF hκ

/-- **Actual failure of a smaller original epi image obstructs larger cokernel-comparison mono.**
For original f epi, F(f) non-epi gives κcoker_F nonmono. The original
coefficient cokernel-comparison arrow retract descends mono from G to F,
so κcoker_G cannot be mono. Its actual κ direction is unchanged, with
no assumed nonflatness, target coker model or expected comparison failure field.

Source: derived here.
-/
theorem not_mono_larger_cokernelComparison_of_not_epi_map [Epi f] [HasCokernel f]
    (hF : ¬ Epi (F.map f)) : ¬ Mono (cokernelComparison f G) := by
  intro hG
  letI := hG
  have hκ : Mono (cokernelComparison f F) := coefficientCokernelComparison_mono r f
  exact not_mono_cokernelComparison_of_not_epi_map F f hF hκ

end CategoryTheory.Limits.WeightedKernel
