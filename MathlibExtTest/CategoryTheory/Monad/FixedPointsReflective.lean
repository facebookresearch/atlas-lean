/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.FixedPointsExponentialIdeal
import MathlibExt.CategoryTheory.PointedEndofunctor
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Tests of the reflection onto fixed objects of an idempotent monad

The abstract tests use an arbitrary monad, with invertible multiplication only where stated, and
an ambient Cartesian monoidal structure only where products are used. No global closed structure
is assumed except in the exponential-ideal section. The concrete tests use the truncation monad
`Trunc` on `Type u`: its fixed objects are the subsingleton types, so `PUnit` is fixed and
`ULift Bool` is not, and the reflector sends `X` to `Trunc X` with unit `Trunc.mk`.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

universe w v u

namespace CategoryTheory.Monad.FixedPointsReflectiveTests

section Local

variable {C : Type u} [Category.{v} C] (T : Monad C)

-- A fixed object is local for the morphisms inverted by `T`, with no idempotence assumed.
example {Y Z' Z : C} [IsIso (T.η.app Y)] (h : Z' ⟶ Z) [IsIso (T.map h)] :
    Function.Bijective fun g : Z ⟶ Y ↦ h ≫ g :=
  T.fixedPointProperty_le_isLocal Y (show IsIso (T.η.app Y) from inferInstance) h
    (show IsIso (T.map h) from inferInstance)

-- Fixed objects are closed under isomorphisms.
example {X Y : C} (e : X ≅ Y) (hX : T.fixedPointProperty X) : T.fixedPointProperty Y :=
  T.fixedPointProperty.prop_of_iso e hX

example {X Y : C} (e : X ≅ Y) (hX : T.fixedPointProperty X) : T.fixedPointProperty Y :=
  T.fixedPointProperty_isClosedUnderIsomorphisms.of_iso e hX

end Local

section Reflection

variable {C : Type u} [Category.{v} C] (T : Monad C) [IsIso T.μ]

example (X : C) : (T.toFixedPoints.obj X).obj = T.obj X := rfl

example {X Y : C} (f : X ⟶ Y) : (T.toFixedPoints.map f).hom = T.map f := rfl

example (X : C) : T.fixedPointsAdjunction.unit.app X = T.η.app X :=
  T.fixedPointsAdjunction_unit_app X

example (Y : T.FixedPoints) : (T.fixedPointsAdjunction.counit.app Y).hom = inv (T.η.app Y.obj) :=
  T.fixedPointsAdjunction_counit_app_hom Y

example {X : C} {Y : T.FixedPoints} (f : T.toFixedPoints.obj X ⟶ Y) :
    T.fixedPointsAdjunction.homEquiv X Y f = T.η.app X ≫ f.hom :=
  T.fixedPointsAdjunction_homEquiv_apply f

-- The inverse transpose is the factorization of `PointedEndofunctor`.
example {X : C} {Y : T.FixedPoints} (g : X ⟶ Y.obj) :
    ((T.fixedPointsAdjunction.homEquiv X Y).symm g).hom =
      PointedEndofunctor.factor T.toFunctor T.η g :=
  T.fixedPointsAdjunction_homEquiv_symm_apply_hom g

-- The reflector is the free algebra functor followed by the identification of algebras of an
-- idempotent monad with fixed objects.
example : T.free ⋙ T.algebraToFixedPoints = T.toFixedPoints := rfl

-- The reflection composed with the inclusion is the monad's functor, on the nose.
example : T.toFixedPoints ⋙ T.fixedPointInclusion = T.toFunctor := rfl

-- Mathlib's reflective API sees exactly this reflector and adjunction.
example : reflector T.fixedPointInclusion = T.toFixedPoints := rfl

example : reflectorAdjunction T.fixedPointInclusion = T.fixedPointsAdjunction := rfl

example : T.fixedPointInclusion_reflective.L = T.toFixedPoints := rfl

example (A : C) (B : T.FixedPoints) (f : T.obj A ⟶ B.obj) :
    (unitCompPartialBijective A (T.fixedPointInclusion.obj_mem_essImage B)).symm f =
      T.η.app A ≫ f :=
  unitCompPartialBijective_symm_apply (i := T.fixedPointInclusion) A
    (T.fixedPointInclusion.obj_mem_essImage B) f

-- Modal induction from locality: `T` inverts its own unit.
example (X Y : C) [IsIso (T.η.app Y)] : Function.Bijective fun g : T.obj X ⟶ Y ↦ T.η.app X ≫ g :=
  T.fixedPointProperty_le_isLocal Y (show IsIso (T.η.app Y) from inferInstance) (T.η.app X)
    (by
      change IsIso (T.map (T.η.app X))
      rw [T.map_unit_app]
      exact isIso_of_comp_hom_eq_id (T.μ.app X) (T.left_unit X))

-- Every limit that exists in `C` of fixed objects is fixed; no limits are assumed in general.
example [Limits.HasTerminal C] : T.fixedPointProperty (⊤_ C) :=
  T.fixedPointProperty.prop_terminal

example {J : Type w} [SmallCategory J] (K : J ⥤ C) [Limits.HasLimit K]
    (hK : ∀ j, T.fixedPointProperty (K.obj j)) : T.fixedPointProperty (Limits.limit K) :=
  T.fixedPointProperty.prop_limit K hK

example (J : Type w) [SmallCategory J] {X : C}
    (p : T.fixedPointProperty.LimitOfShape J X) : T.fixedPointProperty X :=
  (T.fixedPointProperty_isClosedUnderLimitsOfShape J).limitsOfShape_le X ⟨p⟩

-- Products of fixed objects are the products of `C`, with the projections and pairings of `C`.
example [CartesianMonoidalCategory C] (X Y : T.FixedPoints) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

example [CartesianMonoidalCategory C] : (𝟙_ T.FixedPoints).obj = 𝟙_ C := rfl

example [CartesianMonoidalCategory C] (X Y : T.FixedPoints) :
    (fst X Y).hom = fst X.obj Y.obj := rfl

example [CartesianMonoidalCategory C] {W X Y : T.FixedPoints} (f : W ⟶ X) (g : W ⟶ Y) :
    (lift f g).hom = lift f.hom g.hom := rfl

example (J : Type w) [SmallCategory J] [Limits.PreservesLimitsOfShape J T.toFunctor] :
    Limits.PreservesLimitsOfShape J T.toFixedPoints := inferInstance

example (J : Type w) [SmallCategory J] [Limits.PreservesLimitsOfShape J T.toFunctor] :
    Limits.PreservesLimitsOfShape J T.toFixedPoints :=
  T.toFixedPoints_preservesLimitsOfShape J

example [Limits.PreservesFiniteProducts T.toFunctor] :
    Limits.PreservesFiniteProducts T.toFixedPoints :=
  T.toFixedPoints_preservesFiniteProducts

-- A finite-product-preserving idempotent monad has a monoidal reflector.
example [CartesianMonoidalCategory C] [Limits.PreservesFiniteProducts T.toFunctor] :
    T.toFixedPoints.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

end Reflection

section Exponentials

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (T : Monad C) [IsIso T.μ]

-- Only `A` is closed, and only one product comparison is invertible.
example (A Y : C) [Closed A] [IsIso (T.η.app Y)]
    [IsIso (prodComparison T.toFunctor A ((ihom A).obj Y))] :
    T.fixedPointProperty ((ihom A).obj Y) :=
  inferInstanceAs (IsIso (T.η.app ((ihom A).obj Y)))

example (X Y : C) [Closed X] [Closed (T.obj X)] [IsIso (T.η.app Y)]
    [∀ W, IsIso (prodComparison T.toFunctor X W)]
    [∀ W, IsIso (prodComparison T.toFunctor (T.obj X) W)] :
    IsIso ((pre (B := X) (T.η.app X)).app Y) :=
  T.isIso_pre_unit_app X Y

-- Through the isomorphism, a map `W ⟶ X ⟹ Y` lifts along precomposition with the unit.
example (X Y : C) [Closed X] [Closed (T.obj X)] [IsIso (T.η.app Y)]
    [∀ W, IsIso (prodComparison T.toFunctor X W)]
    [∀ W, IsIso (prodComparison T.toFunctor (T.obj X) W)] {W : C} (f : W ⟶ (ihom X).obj Y) :
    T.η.app X ▷ W ≫ uncurry (f ≫ inv ((pre (B := X) (T.η.app X)).app Y)) = uncurry f := by
  rw [← uncurry_pre_app (B := X), Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable (B : T.FixedPoints) [Closed B.obj] [∀ Z, IsIso (prodComparison T.toFunctor B.obj Z)]

/-- Under the product hypothesis, `B.obj ⟹ Y.obj` is fixed for every fixed `Y`. -/
theorem ihomFixed : ∀ Y : T.FixedPoints, T.fixedPointProperty ((ihom B.obj).obj Y.obj) :=
  fun Y ↦ T.isIso_unit_app_ihom B.obj Y.obj

example (Y : T.FixedPoints) :
    letI := T.fixedPointsClosed B (ihomFixed T B)
    ((ihom B).obj Y).obj = (ihom B.obj).obj Y.obj := rfl

example (Y : T.FixedPoints) :
    letI := T.fixedPointsClosed B (ihomFixed T B)
    ((ihom.coev B).app Y).hom = (ihom.coev B.obj).app Y.obj :=
  T.fixedPointsClosed_unit_app_hom B _ Y

example (Y : T.FixedPoints) :
    letI := T.fixedPointsClosed B (ihomFixed T B)
    ((ihom.ev B).app Y).hom = (ihom.ev B.obj).app Y.obj :=
  T.fixedPointsClosed_counit_app_hom B _ Y

example {Y Z : T.FixedPoints} (f : B ⊗ Y ⟶ Z) :
    letI := T.fixedPointsClosed B (ihomFixed T B)
    (curry f).hom = curry f.hom :=
  T.fixedPointsClosed_homEquiv_apply_hom B _ f

example {Y Z : T.FixedPoints}
    (g : Y ⟶ (T.fixedPointsClosed B (ihomFixed T B)).rightAdj.obj Z) :
    letI := T.fixedPointsClosed B (ihomFixed T B)
    (uncurry g).hom = uncurry g.hom :=
  T.fixedPointsClosed_homEquiv_symm_apply_hom B _ g

end Exponentials

section ExponentialIdeal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  (T : Monad C) [IsIso T.μ]
  [Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) T.toFunctor]

example : ExponentialIdeal T.fixedPointInclusion := inferInstance

example : ExponentialIdeal T.fixedPointInclusion := T.fixedPointInclusion_exponentialIdeal

-- The fixed objects are Cartesian closed with the exponentials of `C`, objectwise.
example (B Y : T.FixedPoints) :
    letI : MonoidalClosed T.FixedPoints :=
      ⟨fun B ↦ T.fixedPointsClosed B fun Y ↦ T.isIso_unit_app_ihom B.obj Y.obj⟩
    ((ihom B).obj Y).obj = (ihom B.obj).obj Y.obj := rfl

-- Mathlib's construction for reflective exponential ideals applies, with the same carriers.
example (B Y : T.FixedPoints) :
    letI : MonoidalClosed T.FixedPoints :=
      cartesianClosedOfReflective' T.fixedPointInclusion
        (T.fixedPointProperty.lift T.fixedPointInclusion.essImage.ι fun X ↦
          T.fixedPointProperty.prop_of_iso X.property.getIso X.property.witness.property)
        (Iso.refl _)
    ((ihom B).obj Y).obj = (ihom B.obj).obj Y.obj := rfl

-- Mathlib's converse recovers preservation of binary products by the reflector.
example [BraidedCategory C] : Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair)
    (reflector T.fixedPointInclusion) :=
  preservesBinaryProducts_of_exponentialIdeal _

end ExponentialIdeal

section Truncation

/-- The truncation monad on `Type u`: `X ↦ Trunc X`, with unit `Trunc.mk`. -/
abbrev truncMonad : Monad (Type u) := ofTypeMonad Trunc

instance (X : Type u) : IsIso (truncMonad.μ.app X) :=
  ⟨truncMonad.η.app (Trunc X), by ext x; exact Trunc.eq _ _, truncMonad.left_unit X⟩

instance : IsIso truncMonad.{u}.μ := NatIso.isIso_of_isIso_app _

instance (X Y : Type u) : IsIso (prodComparison truncMonad.toFunctor X Y) :=
  ⟨↾fun (p : Trunc X × Trunc Y) ↦ Trunc.bind p.1 fun x ↦ Trunc.map (fun y ↦ (x, y)) p.2,
    by ext x; exact Trunc.eq _ _, by ext x <;> exact Trunc.eq _ _⟩

instance : Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) truncMonad.{u}.toFunctor :=
  preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison _

-- `PUnit` is fixed.
instance : IsIso (truncMonad.η.app PUnit.{u + 1}) :=
  ⟨↾fun _ ↦ PUnit.unit, by ext x; rfl, by ext x; exact Trunc.eq _ _⟩

-- `ULift Bool` is not fixed: the unit identifies its two elements.
example : ¬ truncMonad.fixedPointProperty (ULift.{u} Bool) := by
  intro h
  have := ((isIso_iff_bijective _).1 h).1 (a₁ := ULift.up true) (a₂ := ULift.up false)
    (Trunc.eq _ _)
  simp at this

-- The reflection of `ULift Bool` is `Trunc (ULift Bool)`, with unit `Trunc.mk`.
example : (truncMonad.toFixedPoints.obj (ULift.{u} Bool)).obj = Trunc (ULift Bool) := rfl

example (X : Type u) :
    truncMonad.fixedPointsAdjunction.unit.app X = ↾(Trunc.mk : X → Trunc X) := rfl

-- The counit at `PUnit` is the inverse of `Trunc.mk`, sending every element to `PUnit.unit`.
example (t : Trunc PUnit.{u + 1}) :
    (truncMonad.fixedPointsAdjunction.counit.app
      ⟨PUnit, show IsIso (truncMonad.η.app PUnit) from inferInstance⟩).hom t = PUnit.unit :=
  rfl

-- Products of fixed objects are the Cartesian products of types.
example (X Y : truncMonad.{u}.FixedPoints) : (X ⊗ Y).obj = (X.obj × Y.obj) := rfl

-- Functions into a subsingleton form a fixed object, and the fixed objects form an
-- exponential ideal of `Type u`.
example (A : Type u) : truncMonad.fixedPointProperty ((ihom A).obj PUnit.{u + 1}) :=
  inferInstanceAs (IsIso (truncMonad.η.app ((ihom A).obj PUnit)))

example : ExponentialIdeal truncMonad.{u}.fixedPointInclusion := inferInstance

-- Precomposition with `Trunc.mk` identifies `Trunc (ULift Bool) ⟹ PUnit` with
-- `ULift Bool ⟹ PUnit`.
example : IsIso ((pre (B := ULift.{u} Bool) (truncMonad.η.app (ULift Bool))).app PUnit) :=
  inferInstance

end Truncation

end CategoryTheory.Monad.FixedPointsReflectiveTests
