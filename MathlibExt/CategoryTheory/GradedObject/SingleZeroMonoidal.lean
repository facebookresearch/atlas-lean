/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.GradedObject.KoszulBraiding
public import Mathlib.CategoryTheory.GradedObject.Single

/-!
# The native degree-zero inclusion is Koszul monoidal

The existing single-degree functor and graded tensor coproduct give a
canonical tensor comparison. Only the `(0, 0)` summand is noninitial.
The actual inclusion and coproduct descent are inverse maps. The native
coordinate formulas prove their monoidal coherence. The Koszul sign on
this summand is one, so the same functor is lax braided.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor CategoryTheory.GradedObject.Koszul

universe u v

namespace CategoryTheory.GradedObject.SingleZero

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Gr" => GradedObject ℕ MC
local notation "S" => (GradedObject.single₀ ℕ : MC ⥤ Gr)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

private theorem single_id_zero (X : MC) (n : ℕ) (hn : n ≠ 0) :
    𝟙 (S.obj X n) = 0 := (GradedObject.isInitialSingleObjApply 0 X n hn).hom_ext _ _

private theorem tensor_id_zero_left {X Y : MC} (h : 𝟙 X = 0) : 𝟙 (X ⊗ Y) = 0 := by
  calc
    𝟙 (X ⊗ Y) = (tensorRight Y).map (𝟙 X) := ((tensorRight Y).map_id X).symm
    _ = 0 := by rw [h, Functor.map_zero]

private theorem tensor_id_zero_right {X Y : MC} (h : 𝟙 Y = 0) : 𝟙 (X ⊗ Y) = 0 := by
  calc
    𝟙 (X ⊗ Y) = (tensorLeft X).map (𝟙 Y) := ((tensorLeft X).map_id Y).symm
    _ = 0 := by rw [h, Functor.map_zero]

private theorem hom_ext_id_zero {X Y : MC} (h : 𝟙 X = 0) (f g : X ⟶ Y) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, h, zero_comp, zero_comp]

/-- Maps from a tensor of degree-zero objects are determined by the actual `(0, 0)` inclusion. -/
theorem tensor_ext_zero {X Y : MC} {T : Gr} (f g : S.obj X ⊗ S.obj Y ⟶ T)
    (h : GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj Y) 0 0 0 rfl ≫ f 0 =
      GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj Y) 0 0 0 rfl ≫ g 0) : f = g := by
  funext n
  apply GradedObject.Monoidal.tensorObj_ext
  intro p q hpq
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst p; subst q
      have hn : n = 0 := hpq.symm
      subst n
      exact h
    · exact hom_ext_id_zero (tensor_id_zero_right (single_id_zero Y q hq)) _ _
  · exact hom_ext_id_zero (tensor_id_zero_left (single_id_zero X p hp)) _ _

/-- Threefold maps are determined by the actual `(0, 0, 0)` native tensor coordinate. -/
theorem triple_ext_zero {X Y Z : MC} {T : Gr}
    (f g : (S.obj X ⊗ S.obj Y) ⊗ S.obj Z ⟶ T)
    (h : GradedObject.Monoidal.ιTensorObj₃' (S.obj X) (S.obj Y) (S.obj Z) 0 0 0 0 rfl ≫
        f 0 =
      GradedObject.Monoidal.ιTensorObj₃' (S.obj X) (S.obj Y) (S.obj Z) 0 0 0 0 rfl ≫ g 0) :
    f = g := by
  ext n p q r hpqr
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · by_cases hr : r = 0
      · subst p; subst q; subst r
        have hn : n = 0 := hpqr.symm
        subst n
        exact h
      · exact hom_ext_id_zero (tensor_id_zero_right (single_id_zero Z r hr)) _ _
    · exact hom_ext_id_zero
        (tensor_id_zero_left (tensor_id_zero_right (single_id_zero Y q hq))) _ _
  · exact hom_ext_id_zero
      (tensor_id_zero_left (tensor_id_zero_left (single_id_zero X p hp))) _ _

/-- The comparison is the native tensor coproduct descent, with its sole noninitial coordinate. -/
def tensorComparisonHom (X Y : MC) : S.obj X ⊗ S.obj Y ⟶ S.obj (X ⊗ Y) := fun n =>
  GradedObject.Monoidal.tensorObjDesc (fun p q hpq => by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst p; subst q
        have hn : n = 0 := hpq.symm
        subst n
        exact 𝟙 (X ⊗ Y)
      · exact 0
    · exact 0)

/-- The inverse is the native `(0, 0)` tensor inclusion and the unique maps in other degrees. -/
def tensorComparisonInv (X Y : MC) : S.obj (X ⊗ Y) ⟶ S.obj X ⊗ S.obj Y := fun n =>
  if hn : n = 0 then by
    subst n
    exact GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj Y) 0 0 0 rfl
  else 0

@[simp] theorem tensorComparisonInv_zero (X Y : MC) :
    tensorComparisonInv X Y 0 =
      GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj Y) 0 0 0 rfl := rfl

/-- The actual tensor comparison is identity on its sole noninitial summand. -/
@[reassoc (attr := simp)] theorem ι_tensorComparisonHom (X Y : MC) :
    GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj Y) 0 0 0 rfl ≫
      tensorComparisonHom X Y 0 = 𝟙 (X ⊗ Y) := by
  rw [tensorComparisonHom, GradedObject.Monoidal.ι_tensorObjDesc]
  rfl

/-- The tensor comparison and native inclusion are actual inverse maps. -/
def tensorIso (X Y : MC) : S.obj X ⊗ S.obj Y ≅ S.obj (X ⊗ Y) where
  hom := tensorComparisonHom X Y
  inv := tensorComparisonInv X Y
  hom_inv_id := by
    apply tensor_ext_zero
    change _ ≫ tensorComparisonHom X Y 0 ≫ tensorComparisonInv X Y 0 = _ ≫ 𝟙 _
    rw [ι_tensorComparisonHom_assoc, tensorComparisonInv_zero, Category.id_comp,
      Category.comp_id]
  inv_hom_id := by
    funext n
    by_cases hn : n = 0
    · subst n
      exact ι_tensorComparisonHom X Y
    · exact (GradedObject.isInitialSingleObjApply 0 (X ⊗ Y) n hn).hom_ext _ _

@[simp] theorem single_map_zero {X Y : MC} (f : X ⟶ Y) : S.map f 0 = f := by
  simp [GradedObject.single]

private theorem ι₃'_tensorComparison_right (X Y Z : MC) :
    GradedObject.Monoidal.ιTensorObj₃' (S.obj X) (S.obj Y) (S.obj Z) 0 0 0 0 rfl ≫
        (tensorComparisonHom X Y ▷ S.obj Z) 0 =
      GradedObject.Monoidal.ιTensorObj (S.obj (X ⊗ Y)) (S.obj Z) 0 0 0 rfl := by
  rw [GradedObject.Monoidal.ιTensorObj₃'_eq _ _ _ 0 0 0 0 rfl 0 rfl,
    Category.assoc, ← tensorHom_id, GradedObject.Monoidal.ι_tensorHom,
    ← tensorHom_comp_tensorHom_assoc]
  simp only [ι_tensorComparisonHom, Category.id_comp, id_tensorHom_id]

private theorem ι₃_tensorComparison_left (X Y Z : MC) :
    GradedObject.Monoidal.ιTensorObj₃ (S.obj X) (S.obj Y) (S.obj Z) 0 0 0 0 rfl ≫
        (S.obj X ◁ tensorComparisonHom Y Z) 0 =
      GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj (Y ⊗ Z)) 0 0 0 rfl := by
  rw [GradedObject.Monoidal.ιTensorObj₃_eq _ _ _ 0 0 0 0 rfl 0 rfl,
    Category.assoc, ← id_tensorHom, GradedObject.Monoidal.ι_tensorHom,
    ← tensorHom_comp_tensorHom_assoc]
  simp only [ι_tensorComparisonHom, Category.id_comp, id_tensorHom_id]

private theorem ι_leftUnitor (X : MC) :
    GradedObject.Monoidal.ιTensorObj (S.obj (𝟙_ MC)) (S.obj X) 0 0 0 rfl ≫
      (λ_ (S.obj X)).hom 0 = (λ_ X).hom := by
  have h : (λ_ (S.obj X)).inv 0 = (λ_ X).inv ≫
      GradedObject.Monoidal.ιTensorObj (S.obj (𝟙_ MC)) (S.obj X) 0 0 0 rfl := by
    rw [GradedObject.Monoidal.leftUnitor_inv_apply]
    simp only [GradedObject.Monoidal.tensorUnit₀, GradedObject.singleObjApplyIso,
      GradedObject.singleObjApplyIsoOfEq, eqToIso_refl, Iso.refl_inv, id_whiskerRight,
      Category.comp_id]
  apply (cancel_epi (λ_ X).inv).mp
  rw [← Category.assoc, ← h]
  simpa only [GradedObject.categoryOfGradedObjects_id] using
    congrArg (fun f => f 0) (Iso.inv_hom_id (λ_ (S.obj X)))

private theorem ι_rightUnitor (X : MC) :
    GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj (𝟙_ MC)) 0 0 0 rfl ≫
      (ρ_ (S.obj X)).hom 0 = (ρ_ X).hom := by
  have h : (ρ_ (S.obj X)).inv 0 = (ρ_ X).inv ≫
      GradedObject.Monoidal.ιTensorObj (S.obj X) (S.obj (𝟙_ MC)) 0 0 0 rfl := by
    rw [GradedObject.Monoidal.rightUnitor_inv_apply]
    simp only [GradedObject.Monoidal.tensorUnit₀, GradedObject.singleObjApplyIso,
      GradedObject.singleObjApplyIsoOfEq, eqToIso_refl, Iso.refl_inv, whiskerLeft_id,
      Category.comp_id]
  apply (cancel_epi (ρ_ X).inv).mp
  rw [← Category.assoc, ← h]
  simpa only [GradedObject.categoryOfGradedObjects_id] using
    congrArg (fun f => f 0) (Iso.inv_hom_id (ρ_ (S.obj X)))

/-- The native single-degree functor has the canonical degree-zero strong monoidal structure. -/
scoped instance monoidal : S.Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := tensorIso
    μIso_hom_natural_left := fun f X' => by
      apply tensor_ext_zero
      change _ ≫ (S.map f ▷ S.obj X') 0 ≫ tensorComparisonHom _ _ 0 =
        _ ≫ tensorComparisonHom _ _ 0 ≫ S.map (f ▷ X') 0
      rw [← tensorHom_id, GradedObject.Monoidal.ι_tensorHom_assoc,
        ι_tensorComparisonHom_assoc, ι_tensorComparisonHom]
      simp only [single_map_zero, GradedObject.categoryOfGradedObjects_id, tensorHom_id,
        Category.id_comp, Category.comp_id]
    μIso_hom_natural_right := fun X' f => by
      apply tensor_ext_zero
      change _ ≫ (S.obj X' ◁ S.map f) 0 ≫ tensorComparisonHom _ _ 0 =
        _ ≫ tensorComparisonHom _ _ 0 ≫ S.map (X' ◁ f) 0
      rw [← id_tensorHom, GradedObject.Monoidal.ι_tensorHom_assoc,
        ι_tensorComparisonHom_assoc, ι_tensorComparisonHom]
      simp only [single_map_zero, GradedObject.categoryOfGradedObjects_id, id_tensorHom,
        Category.id_comp, Category.comp_id]
    associativity := fun X Y Z => by
      apply triple_ext_zero
      change _ ≫ (tensorComparisonHom X Y ▷ S.obj Z) 0 ≫
          tensorComparisonHom (X ⊗ Y) Z 0 ≫ S.map (α_ X Y Z).hom 0 =
        _ ≫ (α_ (S.obj X) (S.obj Y) (S.obj Z)).hom 0 ≫
          (S.obj X ◁ tensorComparisonHom Y Z) 0 ≫ tensorComparisonHom X (Y ⊗ Z) 0
      rw [ι₃'_tensorComparison_right, ι_tensorComparisonHom_assoc,
        GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
        ι₃_tensorComparison_left, ι_tensorComparisonHom]
      simp only [single_map_zero, Category.id_comp, Category.comp_id]
    left_unitality := fun X => by
      apply tensor_ext_zero
      change _ ≫ (λ_ (S.obj X)).hom 0 =
        _ ≫ tensorComparisonHom (𝟙_ MC) X 0 ≫ S.map (λ_ X).hom 0
      rw [ι_leftUnitor, ι_tensorComparisonHom]
      simp only [single_map_zero, Category.id_comp]
    right_unitality := fun X => by
      apply tensor_ext_zero
      change _ ≫ (ρ_ (S.obj X)).hom 0 =
        _ ≫ tensorComparisonHom X (𝟙_ MC) 0 ≫ S.map (ρ_ X).hom 0
      rw [ι_rightUnitor, ι_tensorComparisonHom]
      simp only [single_map_zero, Category.id_comp] }

attribute [local instance] monoidal

/-- The canonical degree-zero comparison preserves the Koszul braiding, whose sign here is one. -/
scoped instance laxBraided : S.LaxBraided where
  toLaxMonoidal := monoidal.toLaxMonoidal
  braided X Y := by
    apply tensor_ext_zero
    change _ ≫ tensorComparisonHom X Y 0 ≫ S.map (β_ X Y).hom 0 =
      _ ≫ HomologicalComplex.GradedHomology.koszulSwapHom (S.obj X) (S.obj Y) 0 ≫
        tensorComparisonHom Y X 0
    rw [ι_tensorComparisonHom_assoc,
      HomologicalComplex.GradedHomology.ι_koszulSwapHom_assoc, ι_tensorComparisonHom]
    simp only [single_map_zero, HomologicalComplex.GradedHomology.sign, zero_mul, pow_zero,
      one_smul, Category.id_comp, Category.comp_id]

end CategoryTheory.GradedObject.SingleZero
