/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitiveComparison
public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunnethFunctor

/-!
# Skew-kernel comparisons for general local coalgebra images

The native local comonoid construction also applies to coalgebras without
a multiplication. Its actual unit and tensor comparisons transport the
two-point skew equation. Native kernel comparison and cancellation give
the skew map, with preservation of the selected kernel needed only for
its isomorphism. The canonical skew equation and kernel remain unchanged.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ComonObj

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [IsIso (ε F)]

private theorem rightInsertion_tensorator {X : C} (h : 𝟙_ C ⟶ X) :
    SkewPrimitives.rightInsertion (Bimon.LocalImage.skewPoint F h) ≫ μ F X X =
      F.map (SkewPrimitives.rightInsertion h) := by
  rw [SkewPrimitives.rightInsertion, id_tensorHom, Bimon.LocalImage.skewPoint,
    whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
    right_unitality_inv_assoc, ← F.map_comp, SkewPrimitives.rightInsertion, id_tensorHom]

private theorem leftInsertion_tensorator {X : C} (g : 𝟙_ C ⟶ X) :
    SkewPrimitives.leftInsertion (Bimon.LocalImage.skewPoint F g) ≫ μ F X X =
      F.map (SkewPrimitives.leftInsertion g) := by
  rw [SkewPrimitives.leftInsertion, tensorHom_id, Bimon.LocalImage.skewPoint,
    comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    left_unitality_inv_assoc, ← F.map_comp, SkewPrimitives.leftInsertion, tensorHom_id]

variable (X : C) [ComonObj X] [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]

/-- The actual local comonoid image transports the source skew equation. -/
@[reassoc]
theorem skewEquation_tensorator (g h : 𝟙_ C ⟶ X) :
    SkewPrimitives.equation
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) ≫ μ F X X =
      F.map (SkewPrimitives.equation g h) := by
  simp only [SkewPrimitives.equation, Preadditive.sub_comp, Preadditive.add_comp,
    Functor.map_sub, Functor.map_add]
  rw [comul_tensorator F X, rightInsertion_tensorator F h, leftInsertion_tensorator F g]

variable [HasKernels C] [HasKernels D]

/-- The skew comparison uses native descent and is defined without kernel preservation. -/
def skewComparison (g h : 𝟙_ C ⟶ X) :
    F.obj (SkewPrimitives.object g h) ⟶
      SkewPrimitives.object
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  kernel.lift _ (F.map (SkewPrimitives.ι g h)) (by
    apply (cancel_mono (μ F X X)).mp
    rw [zero_comp, Category.assoc, skewEquation_tensorator, ← F.map_comp]
    simp only [SkewPrimitives.ι, kernel.condition, F.map_zero])

/-- The compared skew inclusion is the actual image of the original inclusion. -/
@[reassoc (attr := simp)]
theorem skewComparison_ι (g h : 𝟙_ C ⟶ X) :
    skewComparison F X g h ≫
      SkewPrimitives.ι
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) =
      F.map (SkewPrimitives.ι g h) := kernel.lift_ι _ _ _

private def comparisonKernelMap (g h : 𝟙_ C ⟶ X) :
    kernel (F.map (SkewPrimitives.equation g h)) ⟶
      SkewPrimitives.object
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  kernel.map _ _ (𝟙 (F.obj X)) (inv (μ F X X)) (by
    apply (cancel_mono (μ F X X)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp, skewEquation_tensorator])

private instance comparisonKernelMap_isIso (g h : 𝟙_ C ⟶ X) :
    IsIso (comparisonKernelMap F X g h) := by unfold comparisonKernelMap; infer_instance

/-- Preservation of the actual selected source kernel earns its comparison isomorphism. -/
def skewIso (g h : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (SkewPrimitives.equation g h) 0) F] :
    F.obj (SkewPrimitives.object g h) ≅
      SkewPrimitives.object
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  PreservesKernel.iso F (SkewPrimitives.equation g h) ≪≫ asIso (comparisonKernelMap F X g h)

/-- The earned isomorphism has the original comparison map as its forward morphism. -/
theorem skewIso_hom (g h : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (SkewPrimitives.equation g h) 0) F] :
    (skewIso F X g h).hom = skewComparison F X g h := by
  apply SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
    (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h)
  rw [skewComparison_ι]
  simp only [skewIso, Iso.trans_hom, asIso_hom, Category.assoc]
  have hk : comparisonKernelMap F X g h ≫
      SkewPrimitives.ι
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) =
      kernel.ι (F.map (SkewPrimitives.equation g h)) := by
    simp only [comparisonKernelMap, kernel.map, SkewPrimitives.ι,
      kernel.lift_ι, Category.comp_id]
  rw [hk, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- Selected-kernel preservation makes the native skew comparison invertible. -/
theorem skewComparison_isIso (g h : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (SkewPrimitives.equation g h) 0) F] :
    IsIso (skewComparison F X g h) := by rw [← skewIso_hom F X g h]; infer_instance

end CategoryTheory.ComonObj.LaxImage
