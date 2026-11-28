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

private abbrev Partial (X : Type) : Kleisli partiality.toMonad := Kleisli.mk partiality.toMonad X

private def first : Partial (Option Bool) ⟶ Partial Bool := ⟨↾id⟩
private def second : Partial Bool ⟶ Partial Nat := ⟨↾fun b => if b then some 7 else none⟩

-- Check the identity and all three outcomes of composition without using the generic formula.
example (b : Bool) : Kleisli.Hom.of (𝟙 (Partial Bool)) b = some b := rfl
example : (first ≫ second).of none = none := rfl
example : (first ≫ second).of (some false) = none := rfl
example : (first ≫ second).of (some true) = some 7 := rfl

-- Check the three laws by computing with the extension operation, not by projecting its laws.
example (x : Option Bool) : (partiality.extend (partiality.unit Bool)) x = x := by
  cases x <;> rfl

example (b : Bool) : (partiality.unit Bool ≫ partiality.extend second.of) b = second.of b :=
  rfl

example (x : Option (Option Bool)) :
    (partiality.extend first.of ≫ partiality.extend second.of) x =
      (partiality.extend (first.of ≫ partiality.extend second.of)) x := by
  cases x <;> rfl

example : partiality.HasMonoUnit := by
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
  have h' := (CategoryTheory.mono_iff_injective (constant.unit Bool)).1 (h Bool)
  exact Bool.false_ne_true (h' (a₁ := false) (a₂ := true) rfl)

example : Kleisli.Hom.of (𝟙 (Kleisli.mk constant.toMonad Bool)) false = () := rfl

-- A client uses the proved formula after constructing arrows of Mathlib's Kleisli category.
example : (first ≫ second).of = first.of ≫ partiality.extend second.of :=
  partiality.kleisli_comp_of first second
