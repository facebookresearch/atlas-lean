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

private def optionUnit (X : Type) : X ⟶ Option X := ↾some

private def optionExtend {X Y : Type} (f : X ⟶ Option Y) : Option X ⟶ Option Y :=
  ↾fun x => x.bind fun a => f a

private def partiality : KleisliTriple (Type) where
  obj := Option
  unit := optionUnit
  extend := @optionExtend
  extend_unit _ := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x <;> rfl
  unit_extend _ := rfl
  extend_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x <;> rfl

private lemma partial_obj (X : Type) : partiality.obj X = Option X :=
  (KleisliTriple.mk_components _ _ _ _ _ _).1 X

private lemma partial_unit (X : Type) : partiality.unit X ≍ optionUnit X :=
  (KleisliTriple.mk_components _ _ _ _ _ _).2.1 X

private lemma partial_extend {X Y : Type} (f : X ⟶ partiality.obj Y) (g : X ⟶ Option Y)
    (h : f ≍ g) : partiality.extend f ≍ optionExtend g :=
  (KleisliTriple.mk_components _ _ _ _ _ _).2.2 f g h

private def first : Option Bool ⟶ Option Bool := ↾id
private def second : Bool ⟶ Option Nat := ↾fun b => if b then some 7 else none

private def secondInTriple : Bool ⟶ partiality.obj Nat :=
  second ≫ eqToHom (partial_obj Nat).symm

-- The reassociated unit law cancels a unit inside a longer composite.
example (g : partiality.obj Nat ⟶ Unit) :
    partiality.unit Bool ≫ partiality.extend secondInTriple ≫ g = secondInTriple ≫ g :=
  partiality.unit_extend_assoc secondInTriple g

-- Exercise fusion of two extensions as well as the monad laws.
example {X Y Z : Type} (f : X ⟶ partiality.obj Y) (g : Y ⟶ partiality.obj Z) :
    partiality.extend f ≫ partiality.extend g = partiality.extend (f ≫ partiality.extend g) := by
  simp only [partiality.extend_comp f g]

example {X Y Z : Type} (f : X ⟶ Y) (g : Y ⟶ Z) :
    partiality.toMonad.map (f ≫ g) = partiality.toMonad.map f ≫ partiality.toMonad.map g := by
  simp

example : partiality.toMonad.map (partiality.toMonad.η.app Bool) ≫
    partiality.toMonad.μ.app Bool = 𝟙 _ := by
  simp

section KleisliSimp

variable {X Y Z : Kleisli partiality.toMonad}

example (f : X ⟶ Y) : (𝟙 X ≫ f).of = f.of := by simp

example (f : X ⟶ Y) : (f ≫ 𝟙 Y).of = f.of := by simp

example {A B : Type} (h : A ⟶ B)
    (f : (Kleisli.Adjunction.toKleisli partiality.toMonad).obj B ⟶ Z) :
    ((Kleisli.Adjunction.toKleisli partiality.toMonad).map h ≫ f).of = h ≫ f.of := by
  simp only [Kleisli.category_comp_of, Kleisli.Adjunction.toKleisli_map_of, Category.assoc,
    ← partiality.toMonad.η.naturality_assoc, partiality.toMonad.left_unit, Functor.id_map,
    Category.comp_id f.of]

-- State the normal form with explicit transports so the goal also elaborates under opacity.
example (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of ≫ eqToHom (partiality.toMonad_obj Z.of) =
      (f.of ≫ eqToHom (partiality.toMonad_obj Y.of)) ≫
        partiality.extend (g.of ≫ eqToHom (partiality.toMonad_obj Z.of)) := by
  simp only [Kleisli.category_comp_of, Category.assoc, partiality.toMonad_extend_transport]

end KleisliSimp

private def expected (x : Option Bool) : Option Nat :=
  match x with
  | some true => some 7
  | _ => none

private lemma partial_composite : first ≫ optionExtend second = ↾expected := by
  apply ConcreteCategory.hom_ext
  intro x
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private lemma partial_map :
    optionExtend ((↾Bool.not : Bool ⟶ Bool) ≫ optionUnit Bool) =
      ↾(fun x : Option Bool => x.map Bool.not) := by
  apply ConcreteCategory.hom_ext
  intro x
  cases x <;> rfl

example : partiality.toMonad.obj Bool = Option Bool :=
  (partiality.toMonad_obj Bool).trans (partial_obj Bool)

private abbrev Partial (X : Type) : Kleisli partiality.toMonad := Kleisli.mk partiality.toMonad X

example : Kleisli.Hom.of (𝟙 (Partial Bool)) ≍ ↾(some : Bool → Option Bool) := by
  refine ((comp_eqToHom_heq _ (partiality.toMonad_obj Bool)).symm).trans ?_
  change partiality.toMonad.η.app Bool ≫ eqToHom (partiality.toMonad_obj Bool) ≍ _
  rw [partiality.toMonad_unit_transport]
  exact partial_unit Bool

-- Mathlib's Kleisli homs use the induced monad's object map, so transport each target explicitly.
private def firstArrow : Partial (Option Bool) ⟶ Partial Bool :=
  Kleisli.Hom.mk (first ≫ eqToHom (partial_obj Bool).symm ≫
    eqToHom (partiality.toMonad_obj Bool).symm)

private def secondArrow : Partial Bool ⟶ Partial Nat :=
  Kleisli.Hom.mk (secondInTriple ≫ eqToHom (partiality.toMonad_obj Nat).symm)

example : (firstArrow ≫ secondArrow).of ≍ ↾expected := by
  refine ((comp_eqToHom_heq _ (partiality.toMonad_obj Nat)).symm).trans ?_
  change (firstArrow.of ≫ partiality.toMonad.map secondArrow.of ≫ partiality.toMonad.μ.app Nat) ≫
    eqToHom (partiality.toMonad_obj Nat) ≍ _
  simp only [Category.assoc, partiality.toMonad_extend_transport]
  rw [← Category.assoc]
  refine (heq_comp rfl (partial_obj Bool) (partial_obj Nat) ?_ ?_).trans
    (heq_of_eq partial_composite)
  · simp [firstArrow]
  · apply partial_extend
    simp [secondArrow, secondInTriple]

-- The induced functor sends an ordinary function to its pointwise action on `Option`.
example : partiality.toMonad.map (↾Bool.not : Bool ⟶ Bool) ≍
    ↾(fun x : Option Bool => x.map Bool.not) := by
  let f : Bool ⟶ Bool := ↾Bool.not
  have hm : (partiality.toMonad.map (f ≫ partiality.toMonad.η.app Bool) ≫
      partiality.toMonad.μ.app Bool) = partiality.toMonad.map f := by
    rw [partiality.toMonad.map_comp, Category.assoc, partiality.toMonad.right_unit,
      Category.comp_id]
  have h := partiality.toMonad_extend_transport (f ≫ partiality.toMonad.η.app Bool)
  rw [← Category.assoc, hm, Category.assoc f, partiality.toMonad_unit_transport] at h
  refine ((comp_eqToHom_heq _ (partiality.toMonad_obj Bool)).symm.trans
    (heq_of_eq h)).trans ?_
  rw [eqToHom_comp_heq_iff]
  refine (partial_extend _ _ ?_).trans (heq_of_eq partial_map)
  exact heq_comp rfl rfl (partial_obj Bool) HEq.rfl (partial_unit Bool)

example : partiality.HasMonoUnit := by
  apply partiality.hasMonoUnit_iff.mpr
  intro X
  have hunit : partiality.unit X ≫ eqToHom (partial_obj X) = optionUnit X :=
    eq_of_heq ((comp_eqToHom_heq _ _).trans (partial_unit X))
  have hinj : Function.Injective (partiality.unit X ≫ eqToHom (partial_obj X)) := by
    rw [hunit]
    exact fun _ _ h => Option.some.inj h
  apply (CategoryTheory.mono_iff_injective (partiality.unit X)).2
  intro x y h
  exact hinj (congrArg (fun z : partiality.obj X => eqToHom (partial_obj X) z) h)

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

private lemma constant_obj (X : Type) : constant.obj X = Unit :=
  (KleisliTriple.mk_components _ _ _ _ _ _).1 X

private lemma constant_unit (X : Type) : constant.unit X ≍ ↾(fun _ : X => ()) :=
  (KleisliTriple.mk_components _ _ _ _ _ _).2.1 X

example : ¬ constant.HasMonoUnit := by
  intro h
  have : Subsingleton (constant.obj Bool) := by rw [constant_obj]; infer_instance
  have h' := (CategoryTheory.mono_iff_injective (constant.unit Bool)).mp
    (constant.hasMonoUnit_iff.mp h Bool)
  exact Bool.false_ne_true (h' (a₁ := false) (a₂ := true) (Subsingleton.elim _ _))

private abbrev ConstantBool : Kleisli constant.toMonad := Kleisli.mk constant.toMonad Bool

example : Kleisli.Hom.of (𝟙 ConstantBool) ≍ ↾(fun _ : Bool => ()) := by
  refine ((comp_eqToHom_heq _ (constant.toMonad_obj Bool)).symm).trans ?_
  change constant.toMonad.η.app Bool ≫ eqToHom (constant.toMonad_obj Bool) ≍ _
  rw [constant.toMonad_unit_transport]
  exact constant_unit Bool
