/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.TensorFunctorTransport

/-!
# Lax monoidal transport of native mixed complexes

The tensorator is the componentwise comparison descended from the original
lax tensor maps. The unit uses the native single-complex functor. Its
coherences follow from the original lax monoidal coherences on actual
native tensor summands. No tensor comparison is assumed invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open Functor.LaxMonoidal

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [HasZeroObject C] [HasZeroObject D]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [(curriedTensor D).Additive] [∀ X : D, ((curriedTensor D).obj X).Additive]
  [∀ X Y : GradedObject ℕ C, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject ℕ D, GradedObject.HasTensor X Y]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y Z W : GradedObject ℕ C, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z W : GradedObject ℕ D, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℕ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]

/-- The original lax unit map, in the native degree-zero chain complex. -/
def mapUnitChain : (tensorUnit (C := D)).underlying ⟶
    (F.mapMixedComplexObj (tensorUnit (C := C))).underlying :=
  (HomologicalComplex.single D (ComplexShape.down ℕ) 0).map (ε F) ≫
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).inv.app (𝟙_ C)

/-- The lax unit on mixed complexes has zero B on both sides. -/
def mapUnit : tensorUnit (C := D) ⟶ F.mapMixedComplexObj (tensorUnit (C := C)) where
  underlying := mapUnitChain F
  comm_B' n := by simp [Functor.mapMixedComplexObj_B, tensorUnit_B]

@[simp] theorem mapUnit_underlying : (mapUnit F).underlying = mapUnitChain F := rfl

/-- The left single-degree coordinate of the original lax unit is εF. -/
theorem mapUnit_zero_coordinate :
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ D)).inv ≫
        (mapUnit F).underlying.f 0 ≫
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ C)).hom = ε F := by
  simp [mapUnitChain, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex, HomologicalComplex.single]

/-- The associativity square for the actual descended tensor comparison. -/
theorem tensorMap_associativity (M N P : MixedComplex C) :
    tensorHom (tensorMap F M N) (𝟙 (F.mapMixedComplexObj P)) ≫
        tensorMap F (tensorObj M N) P ≫ F.mapMixedComplexMap (tensorAssociator M N P).hom =
      (tensorAssociator (F.mapMixedComplexObj M) (F.mapMixedComplexObj N)
        (F.mapMixedComplexObj P)).hom ≫
        tensorHom (𝟙 (F.mapMixedComplexObj M)) (tensorMap F N P) ≫
          tensorMap F M (tensorObj N P) := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  simp only [comp_underlying, HomologicalComplex.comp_f, Functor.mapMixedComplexMap_underlying,
    tensorHom_underlying, tensorMap_underlying, tensorMapChain_f, tensorAssociator_hom_underlying,
    Category.assoc]
  rw [tensorTripleιLeft_eq_index (F.mapMixedComplexObj M) (F.mapMixedComplexObj N)
    (F.mapMixedComplexObj P) p q r (p + q) n rfl h]
  simp only [nativeTensorHom_ι_assoc, ι_tensorMapDegree, ι_tensorMapDegree_assoc,
    CategoryTheory.MonoidalCategory.tensorHom_id, id_underlying, HomologicalComplex.id_f,
    ← comp_whiskerRight_assoc, tensor_units_smul_whiskerRight, Category.assoc]
  rw [← F.map_comp, tensorTripleι_associator]
  rw [tensorTripleι_associator_assoc, tensorTripleιRight_eq_index
    (F.mapMixedComplexObj M) (F.mapMixedComplexObj N) (F.mapMixedComplexObj P)
    p q r (q + r) n rfl (by omega)]
  simp only [nativeTensorHom_ι_assoc, ι_tensorMapDegree, ι_tensorMapDegree_assoc,
    id_tensorHom, id_underlying, HomologicalComplex.id_f, ← whiskerLeft_comp_assoc,
    F.map_comp, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.associativity_assoc]

/-- Left unitality is proved through the original native inverse unitor,
its single-degree summand, and the original lax unit equation. -/
theorem tensorMap_left_unitality (M : MixedComplex C) :
    tensorHom (mapUnit F) (𝟙 (F.mapMixedComplexObj M)) ≫
        tensorMap F tensorUnit M ≫ F.mapMixedComplexMap (tensorLeftUnitor M).hom =
      (tensorLeftUnitor (F.mapMixedComplexObj M)).hom := by
  apply MixedComplex.hom_ext
  ext n
  apply (cancel_epi (HomologicalComplex.leftUnitor (F.mapMixedComplexObj M).underlying).inv.f n).1
  change (HomologicalComplex.leftUnitor' (F.mapMixedComplexObj M).underlying).inv n ≫ _ = _
  rw [HomologicalComplex.leftUnitor'_inv]
  simp only [comp_underlying, HomologicalComplex.comp_f, tensorHom_underlying,
    tensorMap_underlying, tensorMapChain_f, tensorLeftUnitor_hom_underlying,
    Category.assoc, nativeTensorHom_ι, ι_tensorMapDegree, mapUnit_underlying]
  rw [← comp_whiskerRight_assoc, mapUnit_zero_coordinate]
  simp only [Functor.map_comp, Category.assoc]
  rw [Functor.LaxMonoidal.left_unitality_inv_assoc]
  simp

/-- Right unitality retains the original native unit and comparison maps. -/
theorem tensorMap_right_unitality (M : MixedComplex C) :
    tensorHom (𝟙 (F.mapMixedComplexObj M)) (mapUnit F) ≫
        tensorMap F M tensorUnit ≫ F.mapMixedComplexMap (tensorRightUnitor M).hom =
      (tensorRightUnitor (F.mapMixedComplexObj M)).hom := by
  apply MixedComplex.hom_ext
  ext n
  apply (cancel_epi (HomologicalComplex.rightUnitor (F.mapMixedComplexObj M).underlying).inv.f n).1
  change (HomologicalComplex.rightUnitor' (F.mapMixedComplexObj M).underlying).inv n ≫ _ = _
  rw [HomologicalComplex.rightUnitor'_inv]
  simp only [comp_underlying, HomologicalComplex.comp_f, tensorHom_underlying,
    tensorMap_underlying, tensorMapChain_f, tensorRightUnitor_hom_underlying,
    Category.assoc, nativeTensorHom_ι, ι_tensorMapDegree, mapUnit_underlying]
  rw [← whiskerLeft_comp_assoc, mapUnit_zero_coordinate]
  simp only [Functor.map_comp, Category.assoc]
  rw [Functor.LaxMonoidal.right_unitality_inv_assoc]
  simp

/-- Every separately additive lax monoidal ambient functor acts lax
monoidally on the original native mixed-complex category. -/
noncomputable instance instMapMixedComplexLaxMonoidal : F.mapMixedComplex.LaxMonoidal where
  ε := mapUnit F
  μ := tensorMap F
  μ_natural_left f N := by
    simpa only [← Functor.mapMixedComplex_map, Functor.map_id] using
      tensorMap_naturality F f (𝟙 N)
  μ_natural_right M f := by
    simpa only [← Functor.mapMixedComplex_map, Functor.map_id] using
      tensorMap_naturality F (𝟙 M) f
  associativity := tensorMap_associativity F
  left_unitality M := (tensorMap_left_unitality F M).symm
  right_unitality M := (tensorMap_right_unitality F M).symm

@[simp] theorem mapMixedComplex_μ (M N : MixedComplex C) :
    μ F.mapMixedComplex M N = tensorMap F M N := rfl

@[simp] theorem mapMixedComplex_ε : ε F.mapMixedComplex = mapUnit F := rfl

end MixedComplex
