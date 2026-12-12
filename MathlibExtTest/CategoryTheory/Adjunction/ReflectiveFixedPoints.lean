/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Adjunction.ReflectiveFixedPoints
import MathlibExt.CategoryTheory.Monad.FixedPointsExponentialIdeal
import MathlibExt.CategoryTheory.Cohesive.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests of fixed objects of an adjunction with a fully faithful right adjoint

The abstract tests use an arbitrary adjunction `q : F ⊣ G` in independent universes. Preservation
of limits by `q.toMonad.toFunctor` needs no full faithfulness; the rest assumes that `G` is fully
faithful. The equivalence with the fixed objects is checked on objects, morphisms, units and
counits in both directions. For a cohesive adjoint string, the shape and sharp monads have
reflective fixed objects with the units of the string, and under Cartesian closure these form
exponential ideals.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

universe w v u v' u'

namespace CategoryTheory.Adjunction.ReflectiveFixedPointsTests

section Preservation

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}
  (q : F ⊣ G)

-- No full faithfulness is needed for preservation by `F ⋙ G`.
example (J : Type w) [SmallCategory J] [Limits.PreservesLimitsOfShape J F] :
    Limits.PreservesLimitsOfShape J q.toMonad.toFunctor :=
  q.toMonad_preservesLimitsOfShape J

example [Limits.PreservesFiniteProducts F] : Limits.PreservesFiniteProducts q.toMonad.toFunctor :=
  q.toMonad_preservesFiniteProducts

-- A fixed object of `q.toMonad` has invertible unit of `q`, for any adjunction.
example (X : q.toMonad.FixedPoints) : IsIso (q.unit.app X.obj) :=
  q.isIso_unit_app_fixedPoints_obj X

end Preservation

section FullyFaithful

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}
  (q : F ⊣ G) [G.Full] [G.Faithful]

example : IsIso q.toMonad.μ := q.toMonad_μ_isIso

example (X : C) : q.toMonad.fixedPointProperty X ↔ G.essImage X := by
  rw [q.toMonad_fixedPointProperty_eq_essImage]

example (X : q.toMonad.FixedPoints) : IsIso (q.unit.app X.obj) := inferInstance

-- The reflection onto fixed objects has the unit of `q`.
example (X : C) : q.toMonad.fixedPointsAdjunction.unit.app X = q.unit.app X := rfl

example (X : C) : (q.toMonad.toFixedPoints.obj X).obj = G.obj (F.obj X) := rfl

-- The equivalence uses `G` in one direction and `F` in the other.
example (A : D) : (q.fixedPointsEquivalence.functor.obj A).obj = G.obj A :=
  q.fixedPointsEquivalence_functor_obj_obj A

example {A B : D} (f : A ⟶ B) : (q.fixedPointsEquivalence.functor.map f).hom = G.map f :=
  q.fixedPointsEquivalence_functor_map_hom f

example : q.fixedPointsEquivalence.functor ⋙ q.toMonad.fixedPointInclusion = G := rfl

example (X : q.toMonad.FixedPoints) : q.fixedPointsEquivalence.inverse.obj X = F.obj X.obj :=
  q.fixedPointsEquivalence_inverse_obj X

example {X Y : q.toMonad.FixedPoints} (g : X ⟶ Y) :
    q.fixedPointsEquivalence.inverse.map g = F.map g.hom :=
  q.fixedPointsEquivalence_inverse_map g

example (A : D) : q.fixedPointsEquivalence.unitIso.hom.app A = inv (q.counit.app A) :=
  q.fixedPointsEquivalence_unitIso_hom_app A

example (A : D) : q.fixedPointsEquivalence.unitIso.inv.app A = q.counit.app A :=
  q.fixedPointsEquivalence_unitIso_inv_app A

example (X : q.toMonad.FixedPoints) :
    (q.fixedPointsEquivalence.counitIso.hom.app X).hom = inv (q.unit.app X.obj) :=
  q.fixedPointsEquivalence_counitIso_hom_app_hom X

example (X : q.toMonad.FixedPoints) :
    (q.fixedPointsEquivalence.counitIso.inv.app X).hom = q.unit.app X.obj :=
  q.fixedPointsEquivalence_counitIso_inv_app_hom X

-- The simp set computes the unit and counit of the equivalence.
example (A : D) (X : q.toMonad.FixedPoints) :
    q.counit.app A ≫ q.fixedPointsEquivalence.unitIso.hom.app A = 𝟙 _ ∧
      (q.fixedPointsEquivalence.counitIso.inv.app X).hom = q.unit.app X.obj := by
  simp

-- The counit of the equivalence composed with its inverse is the identity on carriers.
example (X : q.toMonad.FixedPoints) :
    q.unit.app X.obj ≫ (q.fixedPointsEquivalence.counitIso.hom.app X).hom = 𝟙 X.obj := by
  simp

-- If `F` preserves binary products and `C` is Cartesian closed, the fixed objects form an
-- exponential ideal.
example [CartesianMonoidalCategory C] [MonoidalClosed C]
    [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) F] :
    ExponentialIdeal q.toMonad.fixedPointInclusion := inferInstance

end FullyFaithful

section Padding

/-- The adjunction `tensorRight PUnit ⊣ 𝟭` on `Type u`, with unit `x ↦ (x, PUnit.unit)` and
counit `Prod.fst`: its right adjoint is fully faithful and every type is fixed, but its unit and
counit are not identities. -/
abbrev pad : tensorUnitRight (Type u) ⊣ 𝟭 (Type u) :=
  Adjunction.id.ofNatIsoLeft (rightUnitorNatIso (Type u)).symm

-- `ULift Bool`, which the truncation monad does not fix, is fixed here.
example : pad.toMonad.fixedPointProperty (ULift.{u} Bool) :=
  inferInstanceAs (IsIso (pad.unit.app (ULift.{u} Bool)))

example (X : Type u) : (pad.toMonad.toFixedPoints.obj X).obj = (X ⊗ 𝟙_ (Type u)) := rfl

example (X : Type u) (x : X) :
    pad.toMonad.fixedPointsAdjunction.unit.app X x = (x, PUnit.unit) := rfl

example (Y : Type u) : (pad.fixedPointsEquivalence.functor.obj Y).obj = Y := rfl

example (X : pad.toMonad.FixedPoints) :
    pad.fixedPointsEquivalence.inverse.obj X = (X.obj ⊗ 𝟙_ (Type u)) := rfl

-- The unit of the equivalence is `y ↦ (y, PUnit.unit)`, the inverse of the counit `Prod.fst`.
theorem pad_unitIso_hom_app (Y : Type u) :
    pad.fixedPointsEquivalence.unitIso.hom.app Y = (ρ_ Y).inv := by
  rw [fixedPointsEquivalence_unitIso_hom_app]
  exact IsIso.inv_eq_of_inv_hom_id (by simp)

example (Y : Type u) (y : Y) :
    pad.fixedPointsEquivalence.unitIso.hom.app Y y = (y, PUnit.unit) := by
  rw [pad_unitIso_hom_app]
  rfl

-- The counit of the equivalence at a fixed object has carrier `Prod.fst`, the inverse of the unit
-- of `pad`.
theorem pad_counitIso_hom_app_hom (X : pad.toMonad.FixedPoints) :
    (pad.fixedPointsEquivalence.counitIso.hom.app X).hom = (ρ_ X.obj).hom := by
  rw [fixedPointsEquivalence_counitIso_hom_app_hom]
  exact IsIso.inv_eq_of_inv_hom_id (by simp)

example (X : pad.toMonad.FixedPoints) (p : X.obj ⊗ 𝟙_ (Type u)) :
    (pad.fixedPointsEquivalence.counitIso.hom.app X).hom p = p.1 := by
  rw [pad_counitIso_hom_app_hom]
  rfl

end Padding

section Cohesive

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] [CohesiveStructure C D]

open Cohesive

example : Reflective (shape C D).fixedPointInclusion := inferInstance

example : Reflective (sharp C D).fixedPointInclusion := inferInstance

-- The shape-fixed objects are the essential image of the discrete embedding, and the reflection
-- has the unit of `π₀ ⊣ disc`.
example : (shape C D).fixedPointProperty = (CohesiveStructure.disc (C := C) (D := D)).essImage :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).toMonad_fixedPointProperty_eq_essImage

example (X : C) :
    (shape C D).fixedPointsAdjunction.unit.app X =
      (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).unit.app X := rfl

example : (sharp C D).fixedPointProperty =
    (CohesiveStructure.codisc (C := C) (D := D)).essImage :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).toMonad_fixedPointProperty_eq_essImage

-- The base is equivalent to the shape-fixed objects, through `disc` and `π₀`.
example (B : D) :
    ((CohesiveStructure.π₀DiscAdj (C := C) (D := D)).fixedPointsEquivalence.functor.obj B).obj =
      (CohesiveStructure.disc (C := C) (D := D)).obj B := rfl

variable [CartesianMonoidalCategory C] [MonoidalClosed C] [CartesianMonoidalCategory D]

-- Since `π₀` preserves finite products and `Γ` is a right adjoint, the shape-fixed and the
-- sharp-fixed objects form exponential ideals.
example : ExponentialIdeal (shape C D).fixedPointInclusion := inferInstance

example : ExponentialIdeal (sharp C D).fixedPointInclusion := inferInstance

-- Internal modal induction for shape at a shape-fixed object.
example (X Y : C) [IsIso ((shape C D).η.app Y)] :
    IsIso ((pre (B := X) ((shape C D).η.app X)).app Y) := inferInstance

-- The shape-fixed objects are Cartesian closed with the exponentials of `C`.
example (B Y : (shape C D).FixedPoints) :
    letI : MonoidalClosed (shape C D).FixedPoints :=
      ⟨fun B ↦ (shape C D).fixedPointsClosed B fun Y ↦
        (shape C D).isIso_unit_app_ihom B.obj Y.obj⟩
    ((ihom B).obj Y).obj = (ihom B.obj).obj Y.obj := rfl

end Cohesive

end CategoryTheory.Adjunction.ReflectiveFixedPointsTests
