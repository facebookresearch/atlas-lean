/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryKernel

/-!
# The nonzero primitive connecting obstruction

The nonzero class [e] in H¹(ker δ) is killed by the canonical comparison
to ker(H¹δ). The split tensor-image inclusion identifies ker δ with
the kernel of the epimorphic two-coordinate quotient q.

Transporting [e] to H¹(ker q) gives a nonzero class killed by its kernel
comparison. The long exact sequence criterion then shows that the
connecting map H⁰(U ⊞ U) ⟶ H¹(ker q) is nonzero. The detector coordinate
of [e] is one.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "K" => object

/-- The degree-one single-complex homology detector evaluates the class of e to one. -/
theorem primitiveClass_coordinate :
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom
      (homologyMap primitiveDetector 1 primitiveClass) = (1 : ℤ) := by
  rw [primitiveClass_detector]
  exact congrArg (fun f : 𝟙_ MC ⟶ 𝟙_ MC => f (1 : ℤ))
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).inv_hom_id

/-- The comparison H¹(ker δ) ⟶ ker(H¹δ) is not monic for this pointed dg coalgebra. -/
theorem primitiveComparison_not_mono :
    ¬ Mono (homologyKernelComparison (ComonObj.primitiveEquation K g) 1) := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective
    (homologyKernelComparison (ComonObj.primitiveEquation K g) 1)).mp inferInstance
  apply primitiveClass_ne_zero
  exact hi (by simpa only [map_zero] using primitiveClass_comparison_zero)

/-- The comparison H¹(ker δ) ⟶ ker(H¹δ) is not an isomorphism. -/
theorem primitiveComparison_not_isIso :
    ¬ IsIso (homologyKernelComparison (ComonObj.primitiveEquation K g) 1) := by
  intro h
  letI := h
  exact primitiveComparison_not_mono inferInstance

/-- The kernel isomorphism induced by the split tensor-image inclusion preserves the inclusion
into K. -/
@[reassoc (attr := simp)]
theorem primitiveKernelToQuotientKernel_ι :
    primitiveKernelToQuotientKernel.hom ≫ kernel.ι equationQuotient = primitiveι := by
  change (kernelIsoOfEq primitiveEquation_factor).hom ≫
    (kernelCompMono equationQuotient equationImage).hom ≫ kernel.ι equationQuotient = _
  have h : (kernelCompMono equationQuotient equationImage).hom ≫ kernel.ι equationQuotient =
      kernel.ι (equationQuotient ≫ equationImage) := kernel.lift_ι _ _ _
  rw [Category.assoc, h, kernelIsoOfEq_hom_comp_ι]
  rfl

/-- The class of e transported to homology of the quotient kernel. -/
def quotientClass : (kernel equationQuotient).homology 1 :=
  homologyMap primitiveKernelToQuotientKernel.hom 1 primitiveClass

theorem quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective
    (homologyMap primitiveKernelToQuotientKernel.hom 1)).mp inferInstance
  apply primitiveClass_ne_zero
  exact hi (by simpa only [map_zero] using h)

/-- Its ambient-complex homology image is still zero by the kernel inclusion. -/
theorem quotientClass_original_zero : homologyMap (kernel.ι equationQuotient) 1 quotientClass = 0 := by
  have h : homologyMap primitiveKernelToQuotientKernel.hom 1 ≫
      homologyMap (kernel.ι equationQuotient) 1 = homologyMap primitiveι 1 := by
    rw [← homologyMap_comp, primitiveKernelToQuotientKernel_ι]
  have hv := congrArg (fun f : primitives.homology 1 ⟶ K.homology 1 => f primitiveClass) h
  simpa only [quotientClass, primitiveClass_original_zero] using hv

/-- The image-quotient kernel comparison kills this same nonzero class. -/
theorem quotientClass_comparison_zero : homologyKernelComparison equationQuotient 1 quotientClass = 0 := by
  have hi := (ModuleCat.mono_iff_injective (kernel.ι (homologyMap equationQuotient 1))).mp inferInstance
  apply hi
  rw [map_zero]
  have h := congrArg (fun f : (kernel equationQuotient).homology 1 ⟶ K.homology 1 => f quotientClass)
    (homologyKernelComparison_ι equationQuotient 1)
  simpa only [quotientClass_original_zero] using h

/-- The epimorphic quotient has a nonzero connecting morphism into degree-one kernel homology. -/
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
