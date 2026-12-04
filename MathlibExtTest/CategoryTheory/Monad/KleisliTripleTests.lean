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

universe v u

section Simp

variable {C : Type u} [Category.{v} C] (T : KleisliTriple C)

-- Check extension fusion directly, not only through the functor laws.
example {X Y Z : C} (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :
    T.extend f ≫ T.extend g = T.extend (f ≫ T.extend g) := by simp

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.toMonad.map (f ≫ g) = T.toMonad.map f ≫ T.toMonad.map g := by simp

example (X : C) : T.toMonad.map (T.toMonad.η.app X) ≫ T.toMonad.μ.app X = 𝟙 _ := by simp

-- The construction still matches Mathlib's unit rule when used by itself.
example (X : C) : T.toMonad.η.app (T.toMonad.obj X) ≫ T.toMonad.μ.app X = 𝟙 _ := by
  simp only [CategoryTheory.Monad.left_unit, Functor.id_obj]

-- Exercise the direct normal forms with the default simp set.
example {X Y Z : Kleisli T.toMonad} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = f.of ≫ T.extend g.of := by simp

example {X Y : Kleisli T.toMonad} (f : X ⟶ Y) : (𝟙 X ≫ f).of = f.of := by simp

example {X Y : Kleisli T.toMonad} (f : X ⟶ Y) : (f ≫ 𝟙 Y).of = f.of := by simp

example {X Y : C} {Z : Kleisli T.toMonad} (h : X ⟶ Y)
    (f : (Kleisli.Adjunction.toKleisli T.toMonad).obj Y ⟶ Z) :
    ((Kleisli.Adjunction.toKleisli T.toMonad).map h ≫ f).of = h ≫ f.of := by simp

end Simp

private def partiality : KleisliTriple (Type) :=
  KleisliTriple.mk Option (fun _ => ↾some) (fun {_ _} f => ↾fun x => x.bind fun a => f a)
    (by
      intro X
      apply ConcreteCategory.hom_ext
      intro x
      cases x <;> rfl)
    (by intros; rfl)
    (by
      intro X Y Z f g
      apply ConcreteCategory.hom_ext
      intro x
      cases x <;> rfl)

private def first : Option Bool ⟶ partiality.obj Bool := ↾id
private def second : Bool ⟶ partiality.obj Nat := ↾fun b => if b then some 7 else none

-- The reassociated law cancels the unit inside a longer composite.
example (g : partiality.obj Nat ⟶ Unit) :
    partiality.unit Bool ≫ partiality.extend second ≫ g = second ≫ g := by simp

-- Compute the concrete results in the base category independently of the monad and category API.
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

private lemma partial_map (x : Option Bool) :
    (partiality.extend ((↾Bool.not : Bool ⟶ Bool) ≫ partiality.unit Bool)) x =
      x.map Bool.not := by
  cases x <;> rfl

private abbrev Partial (X : Type) : Kleisli partiality.toMonad := Kleisli.mk partiality.toMonad X

example (b : Bool) : Kleisli.Hom.of (𝟙 (Partial Bool)) b = some b := by
  rw [partiality.kleisli_id_of]
  exact partial_unit b

private def firstArrow : Partial (Option Bool) ⟶ Partial Bool := Kleisli.Hom.mk first

private def secondArrow : Partial Bool ⟶ Partial Nat := Kleisli.Hom.mk second

example (x : Option Bool) : (firstArrow ≫ secondArrow).of x = expected x := by
  rw [partiality.kleisli_comp_of]
  exact partial_composite x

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
private def constant : KleisliTriple (Type) :=
  KleisliTriple.mk (fun _ => Unit) (fun _ => ↾fun _ => ()) (fun {_ _} _ => ↾fun _ => ())
    (by
      intro X
      apply ConcreteCategory.hom_ext
      intro x
      rfl)
    (by
      intro X Y f
      apply ConcreteCategory.hom_ext
      intro x
      rfl)
    (by intros; rfl)

example : ¬ constant.HasMonoUnit := by
  intro h
  have h' := (CategoryTheory.mono_iff_injective (constant.unit Bool)).mp
    (constant.hasMonoUnit_iff.mp h Bool)
  exact Bool.false_ne_true (h' (a₁ := false) (a₂ := true) rfl)

private abbrev ConstantBool : Kleisli constant.toMonad := Kleisli.mk constant.toMonad Bool

example : Kleisli.Hom.of (𝟙 ConstantBool) false = () := by
  rw [constant.kleisli_id_of]
  rfl
