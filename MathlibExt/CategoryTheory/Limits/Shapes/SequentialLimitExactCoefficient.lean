/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Original sequential limit comparisons for exact coefficients

Preservation of countable products and kernels gives the comparison of an
original inverse limit with the limit of the mapped tower. The comparison
is constructed through the actual Roos difference kernel. Its projection
laws determine naturality both in the original tower and in the coefficient
functor. Preservation of sequential limits is a conclusion of this
construction, rather than a supplied comparison isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [HasCountableProducts C] [HasKernels C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasCountableProducts D] [HasKernels D]
  (F : C ⥤ D) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F] [PreservesFiniteLimits F]
  (A : ℕᵒᵖ ⥤ C) [HasLimit A] [HasLimit (A ⋙ F)]

/-- The native kernel and product comparisons give the actual mapped limit comparison. -/
def sequentialLimitExactCoefficientIso : F.obj (limit A) ≅ limit (A ⋙ F) :=
  F.mapIso (sequentialLimitKernelIso A) ≪≫
    PreservesKernel.iso F (sequentialDifference A) ≪≫
    kernel.mapIso (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
      (sequentialProductFunctorIso F A) (sequentialProductFunctorIso F A)
      (sequentialProductFunctorIso_difference F A) ≪≫
    (sequentialLimitKernelIso (A ⋙ F)).symm

/-- The constructed comparison retains the original mapped limit inclusion into the product. -/
@[reassoc]
theorem sequentialLimitExactCoefficientIso_hom_toProduct :
    (sequentialLimitExactCoefficientIso F A).hom ≫
        sequentialLimitToProduct (A ⋙ F) =
      F.map (sequentialLimitToProduct A) ≫
        (sequentialProductFunctorIso F A).hom := by
  simp only [sequentialLimitExactCoefficientIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc,
    sequentialLimitKernelIso_inv_comp_toProduct]
  change F.map (sequentialLimitKernelIso A).hom ≫
      (PreservesKernel.iso F (sequentialDifference A)).hom ≫
      kernel.map (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
        (sequentialProductFunctorIso F A).hom
        (sequentialProductFunctorIso F A).hom _ ≫
      kernel.ι (sequentialDifference (A ⋙ F)) = _
  rw [kernel.lift_ι]
  have hp : (PreservesKernel.iso F (sequentialDifference A)).hom ≫
      kernel.ι (F.map (sequentialDifference A)) = F.map (kernel.ι (sequentialDifference A)) := by
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  calc
    _ = (F.map (sequentialLimitKernelIso A).hom ≫
        (PreservesKernel.iso F (sequentialDifference A)).hom ≫
        kernel.ι (F.map (sequentialDifference A))) ≫
        (sequentialProductFunctorIso F A).hom := by simp only [Category.assoc]
    _ = (F.map (sequentialLimitKernelIso A).hom ≫
        F.map (kernel.ι (sequentialDifference A))) ≫
        (sequentialProductFunctorIso F A).hom := by rw [hp]
    _ = _ := by rw [← F.map_comp, sequentialLimitKernelIso_hom_ι]

/-- Every mapped original limit projection is the same projection of the mapped tower. -/
@[reassoc (attr := simp)]
theorem sequentialLimitExactCoefficientIso_hom_π (k : ℕ) :
    (sequentialLimitExactCoefficientIso F A).hom ≫ limit.π (A ⋙ F) (op k) =
      F.map (limit.π A (op k)) := by
  rw [← sequentialLimitToProduct_π (A ⋙ F) k, ← Category.assoc,
    sequentialLimitExactCoefficientIso_hom_toProduct, Category.assoc,
    sequentialProductFunctorIso_hom_π, ← F.map_comp,
    sequentialLimitToProduct_π]

/-- The inverse reads each original mapped projection without changing its coordinate. -/
@[reassoc (attr := simp)]
theorem sequentialLimitExactCoefficientIso_inv_map_π (k : ℕ) :
    (sequentialLimitExactCoefficientIso F A).inv ≫ F.map (limit.π A (op k)) =
      limit.π (A ⋙ F) (op k) := by
  rw [← sequentialLimitExactCoefficientIso_hom_π F A k,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The comparison commutes with every original tower morphism. -/
@[reassoc]
theorem sequentialLimitExactCoefficientIso_naturality
    {A B : ℕᵒᵖ ⥤ C} [HasLimit A] [HasLimit B]
    [HasLimit (A ⋙ F)] [HasLimit (B ⋙ F)] (α : A ⟶ B) :
    F.map (limMap α) ≫ (sequentialLimitExactCoefficientIso F B).hom =
      (sequentialLimitExactCoefficientIso F A).hom ≫
        limMap (Functor.whiskerRight α F) := by
  apply limit.hom_ext
  rintro ⟨k⟩
  simp only [Category.assoc, sequentialLimitExactCoefficientIso_hom_π,
    limMap_π, Functor.whiskerRight_app]
  rw [← F.map_comp, limMap_π, F.map_comp,
    ← Category.assoc, sequentialLimitExactCoefficientIso_hom_π]

/-- Naturality in coefficients follows on the original projections, without a square premise. -/
@[reassoc]
theorem sequentialLimitExactCoefficientIso_coefficient
    {G : C ⥤ D} [G.Additive] [PreservesLimitsOfShape (Discrete ℕ) G]
    [PreservesFiniteLimits G] [HasLimit (A ⋙ G)] (α : F ⟶ G) :
    α.app (limit A) ≫ (sequentialLimitExactCoefficientIso G A).hom =
      (sequentialLimitExactCoefficientIso F A).hom ≫
        limMap (Functor.whiskerLeft A α) := by
  apply limit.hom_ext
  rintro ⟨k⟩
  simp only [Category.assoc, sequentialLimitExactCoefficientIso_hom_π,
    limMap_π, Functor.whiskerLeft_app]
  rw [← α.naturality, ← Category.assoc,
    sequentialLimitExactCoefficientIso_hom_π]

/-- The original mapped limit cone is a limit, earned from the computed comparison. -/
def sequentialLimitExactCoefficientConeIsLimit :
    IsLimit (F.mapCone (limit.cone A)) := by
  refine IsLimit.ofIsoLimit (limit.isLimit (A ⋙ F))
    (Cone.ext (sequentialLimitExactCoefficientIso F A).symm ?_)
  rintro ⟨k⟩
  exact (sequentialLimitExactCoefficientIso_inv_map_π F A k).symm

/-- Countable products and finite limits suffice to preserve this actual inverse limit. -/
theorem sequentialLimitExactCoefficient_preserves : PreservesLimit A F :=
  preservesLimit_of_preserves_limit_cone (limit.isLimit A)
    (sequentialLimitExactCoefficientConeIsLimit F A)

end CategoryTheory.Limits
