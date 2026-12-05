/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monoidal.Closed.RightAdjointInternalHom
import MathlibExt.CategoryTheory.Monad.FixedPointsExponentialIdeal
import MathlibExt.CategoryTheory.Cohesive.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Tests of internal Homs into the image of a right adjoint

The abstract tests use an arbitrary adjunction between Cartesian monoidal categories in
independent universes, with only the named objects closed and only the named product comparisons
invertible; no full faithfulness is assumed. The identity adjunction gives identity components in
both directions. For the reflection onto the fixed objects of an idempotent monad, the inverse
component is precomposition with the unit. For a cohesive adjoint string, the comparison
computes internal Homs into discrete and codiscrete objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

universe v u v' u'

namespace CategoryTheory.Adjunction.RightAdjointInternalHomTests

section Abstract

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (q : F ⊣ G)
  (A : C) [Closed A] [Closed (F.obj A)] [∀ B, IsIso (prodComparison F A B)]

example (Y : D) :
    (q.rightInternalHomIso A).hom.app Y =
      q.homEquiv _ _ (curry (inv (prodComparison F A ((ihom A).obj (G.obj Y))) ≫
        F.map ((ihom.ev A).app (G.obj Y)) ≫ q.counit.app Y)) :=
  q.rightInternalHomIso_hom_app A Y

example (Y : D) :
    (q.rightInternalHomIso A).inv.app Y =
      curry (q.homEquiv _ _ (prodComparison F A (G.obj ((ihom (F.obj A)).obj Y)) ≫
        F.obj A ◁ q.counit.app ((ihom (F.obj A)).obj Y) ≫ (ihom.ev (F.obj A)).app Y)) :=
  q.rightInternalHomIso_inv_app A Y

-- Naturality in the target object `Y : D`.
example {Y Y' : D} (g : Y ⟶ Y') :
    (ihom A).map (G.map g) ≫ (q.rightInternalHomIso A).hom.app Y' =
      (q.rightInternalHomIso A).hom.app Y ≫ G.map ((ihom (F.obj A)).map g) :=
  (q.rightInternalHomIso A).hom.naturality g

-- Naturality in the closed object `A : C`, also after postcomposition.
example {A' : C} [Closed A'] [Closed (F.obj A')] [∀ B, IsIso (prodComparison F A' B)]
    (f : A' ⟶ A) (Y : D) :
    (pre f).app (G.obj Y) ≫ (q.rightInternalHomIso A').hom.app Y =
      (q.rightInternalHomIso A).hom.app Y ≫ G.map ((pre (F.map f)).app Y) :=
  q.rightInternalHomIso_pre f Y

example {A' : C} [Closed A'] [Closed (F.obj A')] [∀ B, IsIso (prodComparison F A' B)]
    (f : A' ⟶ A) (Y : D) {Z : C} (k : G.obj ((ihom (F.obj A')).obj Y) ⟶ Z) :
    (pre f).app (G.obj Y) ≫ (q.rightInternalHomIso A').hom.app Y ≫ k =
      (q.rightInternalHomIso A).hom.app Y ≫ G.map ((pre (F.map f)).app Y) ≫ k :=
  q.rightInternalHomIso_pre_assoc f Y k

end Abstract

section Identity

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (A Y : C) [Closed A]

-- For the identity adjunction both components are identities.
example :
    letI : Closed ((𝟭 C).obj A) := inferInstanceAs (Closed A)
    ((Adjunction.id (C := C)).rightInternalHomIso A).hom.app Y = 𝟙 ((ihom A).obj Y) := by
  let : Closed ((𝟭 C).obj A) := inferInstanceAs (Closed A)
  rw [rightInternalHomIso_hom_app, homEquiv_unit, ← uncurry_id_eq_ev]
  simp only [id_unit, id_counit, NatTrans.id_app, Functor.id_map, Functor.id_obj,
    Functor.comp_obj, Category.id_comp, Category.comp_id, prodComparison_id, IsIso.inv_id,
    curry_uncurry]

example :
    letI : Closed ((𝟭 C).obj A) := inferInstanceAs (Closed A)
    ((Adjunction.id (C := C)).rightInternalHomIso A).inv.app Y = 𝟙 ((ihom A).obj Y) := by
  let : Closed ((𝟭 C).obj A) := inferInstanceAs (Closed A)
  rw [rightInternalHomIso_inv_app, homEquiv_unit, ← uncurry_id_eq_ev]
  simp only [id_unit, id_counit, NatTrans.id_app, Functor.id_map, Functor.id_obj,
    Functor.comp_obj, Category.id_comp, prodComparison_id, MonoidalCategory.whiskerLeft_id,
    curry_uncurry]

end Identity

section FixedPoints

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (T : Monad C) [IsIso T.μ]
  [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) T.toFunctor]
  (A : C) [Closed A] [Closed (T.obj A)]

-- For the reflection onto fixed objects, the inverse component at a fixed object `Y` is
-- precomposition `(T.obj A ⟹ Y.obj) ⟶ (A ⟹ Y.obj)` with the unit `T.η.app A`.
example (Y : T.FixedPoints) :
    letI : Closed (T.toFixedPoints.obj A).obj := inferInstanceAs (Closed (T.obj A))
    letI := T.fixedPointsClosed (T.toFixedPoints.obj A) fun Y ↦
      T.isIso_unit_app_ihom (T.toFixedPoints.obj A).obj Y.obj
    (T.fixedPointsAdjunction.rightInternalHomIso A).inv.app Y =
      (pre (B := A) (T.η.app A)).app Y.obj := by
  let : Closed (T.toFixedPoints.obj A).obj := inferInstanceAs (Closed (T.obj A))
  let := T.fixedPointsClosed (T.toFixedPoints.obj A) fun Y ↦
    T.isIso_unit_app_ihom (T.toFixedPoints.obj A).obj Y.obj
  rw [rightInternalHomIso_inv_app]
  apply uncurry_injective
  rw [uncurry_curry]
  let B := (ihom (T.obj A)).obj Y.obj
  have h₁ : T.η.app (A ⊗ B) ≫ T.map (fst A B) = fst A B ≫ T.η.app A :=
    (T.η.naturality (fst A B)).symm
  have h₂ : T.η.app (A ⊗ B) ≫ T.map (snd A B) = snd A B ≫ T.η.app B :=
    (T.η.naturality (snd A B)).symm
  have key : T.η.app (A ⊗ B) ≫ prodComparison T.toFunctor A B =
      T.η.app A ▷ B ≫ T.obj A ◁ T.η.app B := by
    ext
    · rw [Category.assoc, prodComparison_fst, h₁, Category.assoc, whiskerLeft_fst,
        whiskerRight_fst]
      rfl
    · rw [Category.assoc, prodComparison_snd, h₂, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, whiskerRight_snd]
      rfl
  have hev : ((ihom.ev (T.toFixedPoints.obj A)).app Y).hom = (ihom.ev (T.obj A)).app Y.obj :=
    T.fixedPointsClosed_counit_app_hom _ _ Y
  change T.η.app (A ⊗ B) ≫ prodComparison T.toFunctor A B ≫ T.obj A ◁ inv (T.η.app B) ≫
      ((ihom.ev (T.toFixedPoints.obj A)).app Y).hom = uncurry ((pre (B := A) (T.η.app A)).app Y.obj)
  rw [hev, uncurry_pre, reassoc_of% key, ← MonoidalCategory.whiskerLeft_comp_assoc,
    IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end FixedPoints

section Padding

/-- The adjunction `tensorRight PUnit ⊣ 𝟭` on `Type u`, with unit `x ↦ (x, PUnit.unit)` and
counit `Prod.fst`: a reflection of `Type u` in which every type is fixed but whose unit, counit and
comparison isomorphisms are not identities. -/
abbrev pad : tensorUnitRight (Type u) ⊣ 𝟭 (Type u) :=
  Adjunction.id.ofNatIsoLeft (rightUnitorNatIso (Type u)).symm

instance : Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) (tensorUnitRight (Type u)) :=
  Limits.preservesLimitsOfShape_of_natIso (rightUnitorNatIso (Type u)).symm

example (X : Type u) (x : X) : pad.unit.app X x = (x, PUnit.unit) := rfl

example (Y : Type u) (p : Y ⊗ 𝟙_ (Type u)) : pad.counit.app Y p = p.1 := rfl

-- The inverse component `(A × PUnit ⟶ Y) ⟶ (A ⟶ Y)` inserts `PUnit.unit`.
theorem pad_inv_app (A Y : Type u) (h : A ⊗ 𝟙_ (Type u) ⟶ Y) :
    (pad.rightInternalHomIso A).inv.app Y h = ↾fun a ↦ h (a, PUnit.unit) := by
  rw [rightInternalHomIso_inv_app]
  rfl

theorem pad_inv_app_fst (A Y : Type u) (g : A ⟶ Y) :
    (pad.rightInternalHomIso A).inv.app Y (↾fun p : A ⊗ 𝟙_ (Type u) ↦ g p.1) = g := by
  rw [pad_inv_app]
  rfl

-- The forward component `(A ⟶ Y) ⟶ (A × PUnit ⟶ Y)` precomposes with `Prod.fst`.
theorem pad_hom_app (A Y : Type u) (g : A ⟶ Y) :
    (pad.rightInternalHomIso A).hom.app Y g = ↾fun p : A ⊗ 𝟙_ (Type u) ↦ g p.1 := by
  conv_lhs => rw [← pad_inv_app_fst A Y g]
  exact Iso.inv_hom_id_apply ((pad.rightInternalHomIso A).app Y) _

-- Different maps have different comparisons: negation and the identity of `ULift Bool`.
example : (pad.rightInternalHomIso (ULift.{u} Bool)).hom.app (ULift.{u} Bool)
      (↾fun b ↦ ⟨!b.down⟩) ≠
    (pad.rightInternalHomIso (ULift.{u} Bool)).hom.app (ULift.{u} Bool) (𝟙 _) := by
  rw [pad_hom_app, pad_hom_app]
  intro h
  have := congrArg
    (fun f : ULift.{u} Bool ⊗ 𝟙_ (Type u) ⟶ ULift.{u} Bool ↦ (f (⟨true⟩, PUnit.unit)).down) h
  simp at this

example : (pad.rightInternalHomIso (ULift.{u} Bool)).inv.app (ULift.{u} Bool)
      (↾fun p ↦ ⟨!p.1.down⟩) ≠
    (pad.rightInternalHomIso (ULift.{u} Bool)).inv.app (ULift.{u} Bool) (↾fun p ↦ p.1) := by
  rw [pad_inv_app, pad_inv_app]
  intro h
  have := congrArg (fun f : ULift.{u} Bool ⟶ ULift.{u} Bool ↦ (f ⟨true⟩).down) h
  simp at this

end Padding

section Cohesive

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
  (D : Type u') [Category.{v'} D] [CartesianMonoidalCategory D] [CohesiveStructure C D]

open CohesiveStructure in
-- The internal Hom into a discrete object is discrete: `A ⟹ disc B ≅ disc (π₀ A ⟹ B)`.
example (A : C) [Closed A] [Closed ((π₀ (C := C) (D := D)).obj A)] (B : D) :
    (ihom A).obj ((disc (C := C) (D := D)).obj B) ≅
      (disc (C := C) (D := D)).obj ((ihom ((π₀ (C := C) (D := D)).obj A)).obj B) :=
  ((π₀DiscAdj (C := C) (D := D)).rightInternalHomIso A).app B

open CohesiveStructure in
-- The internal Hom into a codiscrete object is codiscrete: `A ⟹ codisc B ≅ codisc (Γ A ⟹ B)`.
example (A : C) [Closed A] [Closed ((Γ (C := C) (D := D)).obj A)] (B : D) :
    (ihom A).obj ((codisc (C := C) (D := D)).obj B) ≅
      (codisc (C := C) (D := D)).obj ((ihom ((Γ (C := C) (D := D)).obj A)).obj B) :=
  ((ΓCodiscAdj (C := C) (D := D)).rightInternalHomIso A).app B

end Cohesive

end CategoryTheory.Adjunction.RightAdjointInternalHomTests
