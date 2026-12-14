/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.GradedObject

/-!
# Ordinary right-derived families with an independent integer label

For an arbitrary integer-indexed object family, the actual ordinary derived
objects form an integer-pair graded family. Negative derived degrees are the
chosen zero object. Native derived coefficient maps and object maps give
functoriality in both inputs, including noninvertible transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits
open scoped ZeroObject

universe u v uD vD uJ vJ

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The literal ordinary-derived family, extended by zero in negative first degree. -/
def Functor.rightDerivedSecondFamily (F : C ⥤ D) [F.Additive]
    (X : GradedObject ℤ C) : GradedObject (ℤ × ℤ) D := fun pq =>
  match pq.1 with
  | Int.ofNat p => (F.rightDerived p).obj (X pq.2)
  | Int.negSucc _ => 0

/-- A genuine coefficient transformation acts by its native derived components. -/
def NatTrans.rightDerivedSecondFamily {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) (X : GradedObject ℤ C) :
    F.rightDerivedSecondFamily X ⟶ G.rightDerivedSecondFamily X := fun pq => by
  obtain ⟨p, q⟩ := pq
  cases p with
  | ofNat p => exact (NatTrans.rightDerived α p).app (X q)
  | negSucc _ => exact 0

@[simp]
theorem NatTrans.rightDerivedSecondFamily_id (F : C ⥤ D) [F.Additive]
    (X : GradedObject ℤ C) :
    NatTrans.rightDerivedSecondFamily (𝟙 F) X = 𝟙 (F.rightDerivedSecondFamily X) := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  cases p with
  | ofNat p =>
      simpa only [NatTrans.rightDerivedSecondFamily, GradedObject.categoryOfGradedObjects_id]
        using congrArg (fun t => t.app (X q)) (NatTrans.rightDerived_id F p)
  | negSucc _ => exact (isZero_zero D).eq_of_src _ _

@[simp]
theorem NatTrans.rightDerivedSecondFamily_comp {F G E : C ⥤ D}
    [F.Additive] [G.Additive] [E.Additive] (α : F ⟶ G) (β : G ⟶ E)
    (X : GradedObject ℤ C) :
    NatTrans.rightDerivedSecondFamily (α ≫ β) X =
      NatTrans.rightDerivedSecondFamily α X ≫ NatTrans.rightDerivedSecondFamily β X := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  cases p with
  | ofNat p =>
      simpa only [NatTrans.rightDerivedSecondFamily, GradedObject.categoryOfGradedObjects_comp]
        using congrArg (fun t => t.app (X q)) (NatTrans.rightDerived_comp α β p)
  | negSucc _ => simp only [NatTrans.rightDerivedSecondFamily,
      GradedObject.categoryOfGradedObjects_comp, comp_zero]

/-- Actual object-family maps act by the native derived functor in nonnegative degree. -/
def Functor.rightDerivedSecondFamilyMap (F : C ⥤ D) [F.Additive]
    {X Y : GradedObject ℤ C} (f : X ⟶ Y) :
    F.rightDerivedSecondFamily X ⟶ F.rightDerivedSecondFamily Y := fun pq => by
  obtain ⟨p, q⟩ := pq
  cases p with
  | ofNat p => exact (F.rightDerived p).map (f q)
  | negSucc _ => exact 0

@[simp]
theorem Functor.rightDerivedSecondFamilyMap_id (F : C ⥤ D) [F.Additive]
    (X : GradedObject ℤ C) :
    F.rightDerivedSecondFamilyMap (𝟙 X) = 𝟙 (F.rightDerivedSecondFamily X) := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  cases p with
  | ofNat _ => simp only [Functor.rightDerivedSecondFamilyMap,
      GradedObject.categoryOfGradedObjects_id, Functor.map_id]
  | negSucc _ => exact (isZero_zero D).eq_of_src _ _

@[simp]
theorem Functor.rightDerivedSecondFamilyMap_comp (F : C ⥤ D) [F.Additive]
    {X Y Z : GradedObject ℤ C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.rightDerivedSecondFamilyMap (f ≫ g) =
      F.rightDerivedSecondFamilyMap f ≫ F.rightDerivedSecondFamilyMap g := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  cases p with
  | ofNat _ => simp only [Functor.rightDerivedSecondFamilyMap,
      GradedObject.categoryOfGradedObjects_comp, Functor.map_comp]
  | negSucc _ => simp only [Functor.rightDerivedSecondFamilyMap,
      GradedObject.categoryOfGradedObjects_comp, comp_zero]

/-- The two actual input maps commute in the original native derived family. -/
@[reassoc]
theorem NatTrans.rightDerivedSecondFamily_naturality {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) {X Y : GradedObject ℤ C} (f : X ⟶ Y) :
    F.rightDerivedSecondFamilyMap f ≫ NatTrans.rightDerivedSecondFamily α Y =
      NatTrans.rightDerivedSecondFamily α X ≫ G.rightDerivedSecondFamilyMap f := by
  apply GradedObject.hom_ext
  rintro ⟨p, q⟩
  cases p with
  | ofNat p => exact (NatTrans.rightDerived α p).naturality (f q)
  | negSucc _ => simp only [Functor.rightDerivedSecondFamilyMap,
      NatTrans.rightDerivedSecondFamily, GradedObject.categoryOfGradedObjects_comp,
      comp_zero, zero_comp]

/-- The actual graded family is a functor of the original integer object family. -/
def Functor.rightDerivedSecondFamilyFunctor (F : C ⥤ D) [F.Additive] :
    GradedObject ℤ C ⥤ GradedObject (ℤ × ℤ) D where
  obj X := F.rightDerivedSecondFamily X
  map f := F.rightDerivedSecondFamilyMap f
  map_id X := F.rightDerivedSecondFamilyMap_id X
  map_comp f g := F.rightDerivedSecondFamilyMap_comp f g

/-- The coefficient square assembles into an actual natural transformation of family functors. -/
def NatTrans.rightDerivedSecondFamilyFunctor {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) :
    F.rightDerivedSecondFamilyFunctor ⟶ G.rightDerivedSecondFamilyFunctor where
  app X := NatTrans.rightDerivedSecondFamily α X
  naturality {X Y} f := NatTrans.rightDerivedSecondFamily_naturality α f

/-- A diagram of actual additive coefficient functors gives its derived-family diagram. -/
def Functor.rightDerivedSecondFamilyDiagram {J : Type uJ} [Category.{vJ} J]
    (A : J ⥤ (C ⥤ D)) [∀ j, (A.obj j).Additive] (X : GradedObject ℤ C) :
    J ⥤ GradedObject (ℤ × ℤ) D where
  obj j := (A.obj j).rightDerivedSecondFamily X
  map f := NatTrans.rightDerivedSecondFamily (A.map f) X
  map_id j := by rw [A.map_id, NatTrans.rightDerivedSecondFamily_id]
  map_comp f g := by rw [A.map_comp, NatTrans.rightDerivedSecondFamily_comp]

end CategoryTheory
