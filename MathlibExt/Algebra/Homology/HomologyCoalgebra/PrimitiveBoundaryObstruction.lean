/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryKernel

/-!
# The actual nonzero primitive connecting obstruction

The explicit nonzero primitive e-class is killed by the genuine kernel
comparison. Split tensor detection identifies this kernel with the
kernel of the actual epimorphic equation quotient. The transported class
therefore proves that the native quotient connecting obstruction is
nonzero. The original e-coordinate remains one throughout this argument.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "K" => object

/-- The native source-single homology detector gives the original coordinate one. -/
theorem primitiveClass_coordinate :
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom
      (homologyMap primitiveDetector 1 primitiveClass) = (1 : ℤ) := by
  rw [primitiveClass_detector]
  exact congrArg (fun f : 𝟙_ MC ⟶ 𝟙_ MC => f (1 : ℤ))
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).inv_hom_id

/-- The native comparison is not monic on this actual pointed dg coalgebra. -/
theorem primitiveComparison_not_mono :
    ¬ Mono (homologyKernelComparison (ComonObj.primitiveEquation K g) 1) := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective
    (homologyKernelComparison (ComonObj.primitiveEquation K g) 1)).mp inferInstance
  apply primitiveClass_ne_zero
  exact hi (by simpa only [map_zero] using primitiveClass_comparison_zero)

/-- Consequently the actual primitive comparison is not an isomorphism. -/
theorem primitiveComparison_not_isIso :
    ¬ IsIso (homologyKernelComparison (ComonObj.primitiveEquation K g) 1) := by
  intro h
  letI := h
  exact primitiveComparison_not_mono inferInstance

/-- The native split-tensor kernel isomorphism retains the original kernel inclusion. -/
@[reassoc (attr := simp)]
theorem primitiveKernelToQuotientKernel_ι :
    primitiveKernelToQuotientKernel.hom ≫ kernel.ι equationQuotient = primitiveι := by
  change (kernelIsoOfEq primitiveEquation_factor).hom ≫
    (kernelCompMono equationQuotient equationImage).hom ≫ kernel.ι equationQuotient = _
  have h : (kernelCompMono equationQuotient equationImage).hom ≫ kernel.ι equationQuotient =
      kernel.ι (equationQuotient ≫ equationImage) := kernel.lift_ι _ _ _
  rw [Category.assoc, h, kernelIsoOfEq_hom_comp_ι]
  rfl

/-- The same actual nonzero class in the kernel of the epimorphic image quotient. -/
def quotientClass : (kernel equationQuotient).homology 1 :=
  homologyMap primitiveKernelToQuotientKernel.hom 1 primitiveClass

theorem quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective
    (homologyMap primitiveKernelToQuotientKernel.hom 1)).mp inferInstance
  apply primitiveClass_ne_zero
  exact hi (by simpa only [map_zero] using h)

/-- Its original-complex homology image is still zero by the retained kernel inclusion. -/
theorem quotientClass_original_zero : homologyMap (kernel.ι equationQuotient) 1 quotientClass = 0 := by
  have h : homologyMap primitiveKernelToQuotientKernel.hom 1 ≫
      homologyMap (kernel.ι equationQuotient) 1 = homologyMap primitiveι 1 := by
    rw [← homologyMap_comp, primitiveKernelToQuotientKernel_ι]
  have hv := congrArg (fun f : primitives.homology 1 ⟶ K.homology 1 => f primitiveClass) h
  simpa only [quotientClass, primitiveClass_original_zero] using hv

/-- The actual image-quotient kernel comparison kills this same nonzero class. -/
theorem quotientClass_comparison_zero : homologyKernelComparison equationQuotient 1 quotientClass = 0 := by
  have hi := (ModuleCat.mono_iff_injective (kernel.ι (homologyMap equationQuotient 1))).mp inferInstance
  apply hi
  rw [map_zero]
  have h := congrArg (fun f : (kernel equationQuotient).homology 1 ⟶ K.homology 1 => f quotientClass)
    (homologyKernelComparison_ι equationQuotient 1)
  simpa only [quotientClass_original_zero] using h

/-- The actual epimorphic quotient therefore has a nonzero native connecting obstruction. -/
theorem quotient_connecting_ne_zero :
    KernelConnectingObstruction.connecting equationQuotient 0 1 (by norm_num [ComplexShape.up_Rel]) ≠ 0 := by
  intro h
  letI : Mono (homologyKernelComparison equationQuotient 1) :=
    (KernelConnectingObstruction.comparison_mono_iff equationQuotient 0 1
      (by norm_num [ComplexShape.up_Rel])).mpr h
  have hi := (ModuleCat.mono_iff_injective (homologyKernelComparison equationQuotient 1)).mp inferInstance
  apply quotientClass_ne_zero
  exact hi (by simpa only [map_zero] using quotientClass_comparison_zero)

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
