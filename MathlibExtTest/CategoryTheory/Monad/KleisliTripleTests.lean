/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Types.Basic
import MathlibExt.CategoryTheory.Monad.KleisliTriple

/-! # Tests for Kleisli triples and their categories -/

open CategoryTheory

private def partiality : KleisliTriple (Type) where
  obj := Option
  unit _ := ↾some
  extend f := ↾fun x => x.bind fun a => f a
  extend_unit _ := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x <;> rfl
  unit_extend _ := rfl
  extend_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x <;> rfl

private def first : Option Bool ⟶ partiality.obj Bool := ↾id
private def second : Bool ⟶ partiality.obj Nat := ↾fun b => if b then some 7 else none

-- Compute the three laws directly on the partiality operations, without projecting the laws.
example (x : Option Bool) : (partiality.extend (partiality.unit Bool)) x = x := by
  cases x <;> rfl

example (b : Bool) : (partiality.unit Bool ≫ partiality.extend second) b = second b := rfl

example (g : partiality.obj Nat ⟶ Unit) :
    partiality.unit Bool ≫ partiality.extend second ≫ g = second ≫ g := by simp

example (x : Option (Option Bool)) :
    (partiality.extend first ≫ partiality.extend second) x =
      (partiality.extend (first ≫ partiality.extend second)) x := by
  cases x <;> rfl

-- Compute expected identity and composition results in the base category independently.
private lemma partial_unit (b : Bool) : partiality.unit Bool b = some b := rfl

private def expected (x : Option Bool) : Option Nat :=
  match x with
  | some true => some 7
  | _ => none

private lemma partial_composite (x : Option Bool) :
    (first ≫ partiality.extend second) x = expected x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

-- Compute the expected value of the arrow map before testing the induced monad.
private lemma partial_map (x : Option Bool) :
    (partiality.extend ((↾Bool.not : Bool ⟶ Bool) ≫ partiality.unit Bool)) x =
      x.map Bool.not := by
  cases x <;> rfl

example : partiality.toMonad.obj Bool = Option Bool := partiality.toMonad_obj Bool

private abbrev Partial (X : Type) : Kleisli partiality.toMonad := Kleisli.mk partiality.toMonad X

-- The Mathlib hom type uses the induced monad's object map, definitionally `partiality.obj`.
example (b : Bool) : Kleisli.Hom.of (𝟙 (Partial Bool)) b = some b := by
  rw [partiality.kleisli_id_of]
  exact partial_unit b

-- A client constructs genuine Mathlib Kleisli arrows and checks all three possible outcomes.
private def firstArrow : Partial (Option Bool) ⟶ Partial Bool := Kleisli.Hom.mk first

private def secondArrow : Partial Bool ⟶ Partial Nat := Kleisli.Hom.mk second

example (x : Option Bool) : (firstArrow ≫ secondArrow).of x = expected x := by
  rw [partiality.kleisli_comp_of]
  exact partial_composite x

-- The induced functor sends an ordinary function to its pointwise action on `Option`.
example (x : Option Bool) :
    (partiality.toMonad.map (↾Bool.not : Bool ⟶ Bool)) x = x.map Bool.not := by
  rw [partiality.toMonad_map]
  exact partial_map x

example : partiality.HasMonoUnit := by
  apply partiality.hasMonoUnit_iff.mpr
  intro X
  apply (CategoryTheory.mono_iff_injective (partiality.unit X)).2
  intro x y h
  exact Option.some.inj h

-- All objects collapse to one value. The triple and its category still exist without monicity.
private def constant : KleisliTriple (Type) where
  obj _ := Unit
  unit _ := ↾fun _ => ()
  extend _ := ↾fun _ => ()
  extend_unit _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  unit_extend _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  extend_comp _ _ := rfl

example : ¬ constant.HasMonoUnit := by
  intro h
  have h' := (CategoryTheory.mono_iff_injective (constant.unit Bool)).mp
    (constant.hasMonoUnit_iff.mp h Bool)
  exact Bool.false_ne_true (h' (a₁ := false) (a₂ := true) rfl)

private abbrev ConstantBool : Kleisli constant.toMonad := Kleisli.mk constant.toMonad Bool

example : Kleisli.Hom.of (𝟙 ConstantBool) false = () := by
  rw [constant.kleisli_id_of]
  rfl
