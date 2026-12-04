/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.LimitComparison
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
A deliberately different choice of limit: `Bool × ℕ`, with the projections
reversed, limits the diagram `(ℕ, Bool)`. Its image under internal Hom is
compared with a usual-order product of function objects. Both comparison
directions are checked on nonconstant functions using their actual projections.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed

noncomputable section

namespace InternalHomChosenLimitTest

private def F : Discrete WalkingPair ⥤ Type := pair ℕ Bool

private def swappedCone : Cone F :=
  BinaryFan.mk (↾Prod.snd : (Bool × ℕ : Type) ⟶ ℕ) (↾Prod.fst : (Bool × ℕ : Type) ⟶ Bool)

private def swappedIsLimit : IsLimit swappedCone :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ ↾fun x ↦ (g x, f x))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f g m hf hg ↦ by
      ext x
      apply Prod.ext
      · change (m x).1 = g x
        exact ConcreteCategory.congr_hom hg x
      · change (m x).2 = f x
        exact ConcreteCategory.congr_hom hf x)

private def targetCone : Cone (F ⋙ ihom (Bool : Type)) :=
  (Cone.postcompose (pairComp ℕ Bool (ihom (Bool : Type))).inv).obj
    (Types.binaryProductCone ((ihom (Bool : Type)).obj ℕ) ((ihom (Bool : Type)).obj Bool))

private def targetIsLimit : IsLimit targetCone :=
  (IsLimit.postcomposeInvEquiv (pairComp ℕ Bool (ihom (Bool : Type))) _).symm
    (Types.binaryProductLimit _ _)

private def comparison : (ihom (Bool : Type)).obj (Bool × ℕ) ≅ targetCone.pt :=
  (isLimitOfPreserves (ihom (Bool : Type)) swappedIsLimit).conePointUniqueUpToIso targetIsLimit

private theorem comparison_hom_π (j : Discrete WalkingPair) :
    comparison.hom ≫ targetCone.π.app j = (ihom (Bool : Type)).map (swappedCone.π.app j) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ j

private theorem comparison_inv_π (j : Discrete WalkingPair) :
    comparison.inv ≫ (ihom (Bool : Type)).map (swappedCone.π.app j) = targetCone.π.app j :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ j

private def probe : Bool ⟶ (Bool × ℕ : Type) :=
  ↾fun b ↦ (!b, if b then 17 else 3)

example : (show Bool ⟶ (ℕ : Type) from (comparison.hom probe).1) true = 17 := by
  have h := ConcreteCategory.congr_hom (comparison_hom_π ⟨WalkingPair.left⟩) probe
  exact congrArg (fun f : Bool ⟶ (ℕ : Type) ↦ f true) h

example : (show Bool ⟶ (Bool : Type) from (comparison.hom probe).2) false = true := by
  have h := ConcreteCategory.congr_hom (comparison_hom_π ⟨WalkingPair.right⟩) probe
  exact congrArg (fun f : Bool ⟶ (Bool : Type) ↦ f false) h

private def n : Bool ⟶ (ℕ : Type) := ↾fun b ↦ if b then 23 else 5
private def b : Bool ⟶ (Bool : Type) := ↾Bool.not

private def inverseProbe : targetCone.pt := (n, b)
private def decodedProbe : Bool ⟶ (Bool × ℕ : Type) := comparison.inv inverseProbe

example : (decodedProbe true).1 = false := by
  have h := ConcreteCategory.congr_hom (comparison_inv_π ⟨WalkingPair.right⟩) inverseProbe
  exact congrArg (fun f : Bool ⟶ (Bool : Type) ↦ f true) h

example : (decodedProbe false).2 = 5 := by
  have h := ConcreteCategory.congr_hom (comparison_inv_π ⟨WalkingPair.left⟩) inverseProbe
  exact congrArg (fun f : Bool ⟶ (ℕ : Type) ↦ f false) h

/-- The explicit chosen comparison agrees with the canonical comparison after
transporting to the supplied source and target limit cones. -/
example : (ihom (Bool : Type)).map (limit.isoLimitCone ⟨swappedCone, swappedIsLimit⟩).inv ≫
      (preservesLimitIso (ihom (Bool : Type)) F).hom ≫
      (limit.isoLimitCone ⟨targetCone, targetIsLimit⟩).hom = comparison.hom := by
  apply targetIsLimit.hom_ext
  intro j
  have hT : (limit.isoLimitCone ⟨targetCone, targetIsLimit⟩).hom ≫ targetCone.π.app j =
      limit.π (F ⋙ ihom (Bool : Type)) j :=
    limit.isoLimitCone_hom_π ⟨targetCone, targetIsLimit⟩ j
  have hS : (limit.isoLimitCone ⟨swappedCone, swappedIsLimit⟩).inv ≫ limit.π F j =
      swappedCone.π.app j := limit.isoLimitCone_inv_π ⟨swappedCone, swappedIsLimit⟩ j
  simp only [Category.assoc]
  rw [hT, preservesLimitIso_hom_π, ← Functor.map_comp, hS]
  exact (comparison_hom_π j).symm

/-- Exponent naturality uses the native limit comparisons even when the source
category and indexing category have independent universes. -/
example {J : Type*} [Category J] {C : Type*} [Category C] [MonoidalCategory C]
    {A B : C} [Closed A] [Closed B] (a : A ⟶ B) (K : J ⥤ C)
    [HasLimit K] [HasLimit (K ⋙ ihom A)] [HasLimit (K ⋙ ihom B)] :
    (pre a).app (limit K) ≫ (preservesLimitIso (ihom A) K).hom =
      (preservesLimitIso (ihom B) K).hom ≫ limMap (Functor.whiskerLeft K (pre a)) :=
  pre_app_comp_preservesLimitIso_hom a K

end InternalHomChosenLimitTest
