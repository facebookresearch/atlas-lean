/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitives
public import MathlibExt.CategoryTheory.Monoidal.LocalBimonImage

/-!
# Skew-primitive comparison under local monoidal support

An additive braided lax monoidal functor transports a skew equation through
the actual locally invertible tensor comparison. The image bimonoid is the
published native local image. Native kernel descent always defines the
comparison map; preservation of precisely the source skew kernel makes it
invertible. Global strong monoidality or exactness is not required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ComonObj

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]

/-- A chosen point is transported by the actual lax unit comparison. -/
def skewPoint {M : C} (g : 𝟙_ C ⟶ M) : 𝟙_ D ⟶ F.obj M := ε F ≫ F.map g

/-- Transported points retain naturality under a map preserving the original points. -/
theorem skewPoint_naturality {M N : C} (g : 𝟙_ C ⟶ M) (g' : 𝟙_ C ⟶ N)
    (f : M ⟶ N) (hg : g ≫ f = g') :
    skewPoint F g ≫ F.map f = skewPoint F g' := by
  rw [skewPoint, skewPoint, Category.assoc, ← F.map_comp, hg]

private theorem rightInsertion_tensorator {M : C} (h : 𝟙_ C ⟶ M) :
    ComonObj.SkewPrimitives.rightInsertion (skewPoint F h) ≫ μ F M M =
      F.map (ComonObj.SkewPrimitives.rightInsertion h) := by
  rw [ComonObj.SkewPrimitives.rightInsertion, id_tensorHom, skewPoint,
    whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
    right_unitality_inv_assoc, ← F.map_comp,
    ComonObj.SkewPrimitives.rightInsertion, id_tensorHom]

private theorem leftInsertion_tensorator {M : C} (g : 𝟙_ C ⟶ M) :
    ComonObj.SkewPrimitives.leftInsertion (skewPoint F g) ≫ μ F M M =
      F.map (ComonObj.SkewPrimitives.leftInsertion g) := by
  rw [ComonObj.SkewPrimitives.leftInsertion, tensorHom_id, skewPoint,
    comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    left_unitality_inv_assoc, ← F.map_comp,
    ComonObj.SkewPrimitives.leftInsertion, tensorHom_id]

variable (A : Bimon C) [IsIso (μ F A.X.X A.X.X)]
  [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]

/-- The constructed image skew equation recovers the actual source equation
after the locally invertible tensor comparison. -/
@[reassoc]
theorem skewEquation_tensorator (g h : 𝟙_ C ⟶ A.X.X) :
    ComonObj.SkewPrimitives.equation
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) ≫ μ F A.X.X A.X.X =
      F.map (ComonObj.SkewPrimitives.equation g h) := by
  simp only [ComonObj.SkewPrimitives.equation, Preadditive.sub_comp,
    Preadditive.add_comp, Functor.map_sub, Functor.map_add]
  rw [object_comul_tensorator F A, rightInsertion_tensorator F h,
    leftInsertion_tensorator F g]

variable [HasKernels C] [HasKernels D]

/-- Native kernel descent defines the local skew comparison without kernel preservation. -/
def skewComparison (g h : 𝟙_ C ⟶ A.X.X) :
    F.obj (ComonObj.SkewPrimitives.object g h) ⟶
      ComonObj.SkewPrimitives.object
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  kernel.lift _ (F.map (ComonObj.SkewPrimitives.ι g h)) (by
    apply (cancel_mono (μ F A.X.X A.X.X)).mp
    rw [zero_comp, Category.assoc, skewEquation_tensorator,
      ← F.map_comp]
    simp only [ComonObj.SkewPrimitives.ι, kernel.condition, F.map_zero])

/-- The local skew comparison retains the actual image of the source inclusion. -/
@[reassoc (attr := simp)]
theorem skewComparison_ι (g h : 𝟙_ C ⟶ A.X.X) :
    skewComparison F A g h ≫
      ComonObj.SkewPrimitives.ι
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) =
      F.map (ComonObj.SkewPrimitives.ι g h) := kernel.lift_ι _ _ _

private def comparisonKernelMap (g h : 𝟙_ C ⟶ A.X.X) :
    kernel (F.map (ComonObj.SkewPrimitives.equation g h)) ⟶
      ComonObj.SkewPrimitives.object
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  kernel.map _ _ (𝟙 (F.obj A.X.X)) (inv (μ F A.X.X A.X.X)) (by
    apply (cancel_mono (μ F A.X.X A.X.X)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp, skewEquation_tensorator])

private instance comparisonKernelMap_isIso (g h : 𝟙_ C ⟶ A.X.X) :
    IsIso (comparisonKernelMap F A g h) := by
  unfold comparisonKernelMap
  infer_instance

/-- Preservation of the selected skew kernel earns an actual comparison isomorphism. -/
def skewIso (g h : 𝟙_ C ⟶ A.X.X)
    [PreservesLimit (parallelPair (ComonObj.SkewPrimitives.equation g h) 0) F] :
    F.obj (ComonObj.SkewPrimitives.object g h) ≅
      ComonObj.SkewPrimitives.object
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  PreservesKernel.iso F (ComonObj.SkewPrimitives.equation g h) ≪≫
    asIso (comparisonKernelMap F A g h)

/-- The earned isomorphism has the already constructed comparison as its forward map. -/
theorem skewIso_hom (g h : 𝟙_ C ⟶ A.X.X)
    [PreservesLimit (parallelPair (ComonObj.SkewPrimitives.equation g h) 0) F] :
    (skewIso F A g h).hom = skewComparison F A g h := by
  apply (cancel_mono (kernel.ι
    (ComonObj.SkewPrimitives.equation
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h)))).mp
  rw [skewComparison_ι]
  simp only [skewIso, Iso.trans_hom, asIso_hom, Category.assoc]
  have hk : comparisonKernelMap F A g h ≫
      ComonObj.SkewPrimitives.ι
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
        (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) =
      kernel.ι (F.map (ComonObj.SkewPrimitives.equation g h)) := by
    simp only [comparisonKernelMap, kernel.map, ComonObj.SkewPrimitives.ι,
      kernel.lift_ι, Category.comp_id]
  rw [hk, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- Local tensor support and preservation of just this kernel make the comparison invertible. -/
theorem skewComparison_isIso (g h : 𝟙_ C ⟶ A.X.X)
    [PreservesLimit (parallelPair (ComonObj.SkewPrimitives.equation g h) 0) F] :
    IsIso (skewComparison F A g h) := by
  rw [← skewIso_hom F A g h]
  infer_instance

end CategoryTheory.Bimon.LocalImage
