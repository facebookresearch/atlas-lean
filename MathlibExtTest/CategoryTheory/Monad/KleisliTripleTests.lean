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

example (x : Option (Option Bool)) :
    (partiality.extend first ≫ partiality.extend second) x =
      (partiality.extend (first ≫ partiality.extend second)) x := by
  cases x <;> rfl

-- Compute expected identity and composition results in the base category independently.
private lemma partialUnit (b : Bool) : partiality.unit Bool b = some b := rfl

private def expected (x : Option Bool) : Option Nat :=
  match x with
  | some true => some 7
  | _ => none

private lemma partialComposite (x : Option Bool) :
    (first ≫ partiality.extend second) x = expected x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private abbrev Partial (X : Type) : Kleisli partiality.toMonad := Kleisli.mk partiality.toMonad X

example (b : Bool) : partiality.kleisliHomEquiv (Partial Bool) (Partial Bool) (𝟙 _) b = some b := by
  rw [partiality.kleisli_id_of]
  exact partialUnit b

-- A client constructs genuine Mathlib Kleisli arrows and checks all three possible outcomes.
private def firstArrow : Partial (Option Bool) ⟶ Partial Bool :=
  (partiality.kleisliHomEquiv _ _).symm first

private def secondArrow : Partial Bool ⟶ Partial Nat :=
  (partiality.kleisliHomEquiv _ _).symm second

example (x : Option Bool) :
    partiality.kleisliHomEquiv (Partial (Option Bool)) (Partial Nat) (firstArrow ≫ secondArrow) x =
      expected x := by
  simp only [partiality.kleisli_comp_hom_equiv, firstArrow, secondArrow, Equiv.apply_symm_apply]
  exact partialComposite x

example : partiality.HasMonoUnit := by
  apply partiality.has_mono_unit_iff.mpr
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
    (constant.has_mono_unit_iff.mp h Bool)
  exact Bool.false_ne_true (h' (a₁ := false) (a₂ := true) rfl)

private abbrev ConstantBool : Kleisli constant.toMonad := Kleisli.mk constant.toMonad Bool

example : constant.kleisliHomEquiv ConstantBool ConstantBool (𝟙 _) false = () := by
  rw [constant.kleisli_id_of]
  rfl
