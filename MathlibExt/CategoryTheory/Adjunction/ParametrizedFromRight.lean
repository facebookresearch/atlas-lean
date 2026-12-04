/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Parametrized

/-!
# Parametrized adjunctions constructed from the right bifunctor

Given the complete right bifunctor and chosen left adjoints to each of its
slices, conjugate mates define the left parameter maps. The mates composition
laws prove functoriality, and the unit mate equation proves parameter
naturality. Every chosen slice adjunction, including its unit and counit,
is retained.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uA vA uB vB uC vC

open CategoryTheory Opposite

namespace CategoryTheory.Adjunction.ParametrizedFromRight

variable {A : Type uA} [Category.{vA} A]
  {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
  (G : Aᵒᵖ ⥤ C ⥤ B) (L : A → (B ⥤ C))
  (adj : ∀ a, L a ⊣ G.obj (op a))

/-- The complete left parameter functor is constructed from the original right maps by mates. -/
@[implicit_reducible]
def leftFunctor : A ⥤ B ⥤ C where
  obj a := L a
  map {a a'} f := (conjugateEquiv (adj a') (adj a)).symm (G.map f.op)
  map_id a := by
    change (conjugateEquiv (adj a) (adj a)).symm (G.map (𝟙 (op a))) = 𝟙 (L a)
    rw [Functor.map_id, conjugateEquiv_symm_id]
  map_comp {a b c} f g := by
    change (conjugateEquiv (adj c) (adj a)).symm (G.map (g.op ≫ f.op)) =
      (conjugateEquiv (adj b) (adj a)).symm (G.map f.op) ≫
        (conjugateEquiv (adj c) (adj b)).symm (G.map g.op)
    rw [Functor.map_comp]
    exact (conjugateEquiv_symm_comp (adj c) (adj b) (adj a)
      (G.map g.op) (G.map f.op)).symm

/-- The unit mate equation gives full parameter naturality of the chosen Hom functions. -/
theorem homEquiv_parameter {a a' : A} (f : a ⟶ a') (b : B) (c : C)
    (g : (L a').obj b ⟶ c) :
    (adj a).homEquiv b c (((leftFunctor G L adj).map f).app b ≫ g) =
      (adj a').homEquiv b c g ≫ (G.map f.op).app c := by
  have hu := unit_conjugateEquiv_symm (adj a') (adj a) (G.map f.op) b
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change (adj a).unit.app b ≫
      (G.obj (op a)).map
        ((((conjugateEquiv (adj a') (adj a)).symm (G.map f.op)).app b) ≫ g) = _
  rw [Functor.map_comp]
  change (adj a).unit.app b ≫
      (G.obj (op a)).map
        (((conjugateEquiv (adj a') (adj a)).symm (G.map f.op)).app b) ≫
          (G.obj (op a)).map g =
    ((adj a').unit.app b ≫ (G.obj (op a')).map g) ≫ (G.map f.op).app c
  calc
    _ = ((adj a).unit.app b ≫
        (G.obj (op a)).map
          (((conjugateEquiv (adj a') (adj a)).symm (G.map f.op)).app b)) ≫
            (G.obj (op a)).map g := (Category.assoc _ _ _).symm
    _ = ((adj a').unit.app b ≫ (G.map f.op).app ((L a').obj b)) ≫
        (G.obj (op a)).map g :=
      congrArg (fun k => k ≫ (G.obj (op a)).map g) hu.symm
    _ = (adj a').unit.app b ≫
        ((G.map f.op).app ((L a').obj b) ≫ (G.obj (op a)).map g) :=
      Category.assoc _ _ _
    _ = (adj a').unit.app b ≫
        ((G.obj (op a')).map g ≫ (G.map f.op).app c) :=
      congrArg (fun k => (adj a').unit.app b ≫ k) ((G.map f.op).naturality g).symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The right maps and the chosen slice adjunctions construct the full parametrized adjunction. -/
def parametrizedAdjunction : leftFunctor G L adj ⊣₂ G :=
  ParametrizedAdjunction.mk' adj (by
    intro a a' f b c g
    exact homEquiv_parameter G L adj f b c g)

/-- Each slice retains its selected adjunction and hence its original unit and counit. -/
theorem parametrizedAdjunction_adj (a : A) :
    (parametrizedAdjunction G L adj).adj a = adj a :=
  rfl

end CategoryTheory.Adjunction.ParametrizedFromRight
