/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Interchange for individually closed objects

A braiding exchanges the two tensor parameters. Its native adjunction mate
exchanges iterated internal Homs. Neither tensor composite needs a chosen
closed structure, and no closedness of unrelated objects is used.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The associator-dressed inverse braiding between the two iterated tensor-left
functors in a braided monoidal category. -/
def tensorInterchange (A B : C) :
    tensorLeft A ⋙ tensorLeft B ≅ tensorLeft B ⋙ tensorLeft A :=
  (tensorLeftTensor B A).symm ≪≫
    (tensoringLeft C).mapIso (β_ A B).symm ≪≫ tensorLeftTensor A B

/-- For individually closed `A` and `B` in a braided monoidal category, the
natural isomorphism `[B, [A, -]] ≅ [A, [B, -]]`. It is the native adjunction mate
of the associator-dressed inverse braiding, with the opposite mate as inverse. -/
def ihomInterchange (A B : C) [Closed A] [Closed B] :
    ihom A ⋙ ihom B ≅ ihom B ⋙ ihom A :=
  conjugateIsoEquiv ((ihom.adjunction B).comp (ihom.adjunction A))
    ((ihom.adjunction A).comp (ihom.adjunction B)) (tensorInterchange A B)

/-- For closed `A` and `B`, double uncurrying the forward interchange on any
parameterized element `p : P ⟶ [B, [A, X]]` equals double uncurrying `p`
preceded by the associator-dressed inverse braiding `B ⊗ (A ⊗ P) ⟶ A ⊗ (B ⊗ P)`. -/
theorem ihomInterchange_hom_uncurry (A B : C) [Closed A] [Closed B] {P X : C}
    (p : P ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry (p ≫ (ihomInterchange A B).hom.app X)) =
      (α_ B A P).inv ≫ (β_ A B).inv ▷ P ≫ (α_ A B P).hom ≫
        uncurry (uncurry p) := by
  have hc := conjugateEquiv_counit
    ((ihom.adjunction B).comp (ihom.adjunction A))
    ((ihom.adjunction A).comp (ihom.adjunction B))
    (tensorInterchange A B).hom X
  have hp := (tensorInterchange A B).hom.naturality p
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hc
  change B ◁ (A ◁ (ihomInterchange A B).hom.app X) ≫
      (B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X) =
    (tensorInterchange A B).hom.app ((ihom B).obj ((ihom A).obj X)) ≫
      (A ◁ (ihom.ev B).app ((ihom A).obj X) ≫ (ihom.ev A).app X) at hc
  change B ◁ (A ◁ p) ≫ (tensorInterchange A B).hom.app _ =
    (tensorInterchange A B).hom.app P ≫ A ◁ (B ◁ p) at hp
  rw [uncurry_natural_left, uncurry_natural_left]
  simp only [uncurry_eq, whiskerLeft_comp, Category.assoc]
  rw [hc]
  rw [← Category.assoc, hp, Category.assoc]
  simp [tensorInterchange]

/-- For closed `A` and `B`, double uncurrying the inverse interchange on
`p : P ⟶ [A, [B, X]]` is double uncurrying `p` preceded by the
associator-dressed forward braiding `A ⊗ (B ⊗ P) ⟶ B ⊗ (A ⊗ P)`. -/
theorem ihomInterchange_inv_uncurry (A B : C) [Closed A] [Closed B] {P X : C}
    (p : P ⟶ (ihom A).obj ((ihom B).obj X)) :
    uncurry (uncurry (p ≫ (ihomInterchange A B).inv.app X)) =
      (α_ A B P).inv ≫ (β_ A B).hom ▷ P ≫ (α_ B A P).hom ≫
        uncurry (uncurry p) := by
  have h := ihomInterchange_hom_uncurry A B (p ≫ (ihomInterchange A B).inv.app X)
  simp only [Category.assoc, Iso.inv_hom_id_app] at h
  dsimp only [Functor.comp_obj] at h
  simp only [Category.comp_id] at h
  have hh := congrArg (fun q ↦
    ((tensorInterchange A B).inv.app P) ≫ q) h
  simpa [tensorInterchange, Category.assoc] using hh.symm

/-- With only `A` and `D` closed, transpose interchanges based families
`γ : D ⟶ [A, X]` satisfying `z ≫ γ = b` with maps `V : A ⟶ [D, X]`
whose uncurried restriction is `(z ▷ A) ≫ uncurry V = (β_ A P).inv ≫ uncurry b`.
Here the probe `P`, arrow `z : P ⟶ D`, and base family `b : P ⟶ [A, X]`
are arbitrary; no infinitesimal or unit-shaped assumption is imposed. -/
def basedInterchangeEquiv (A D X : C) [Closed A] [Closed D]
    {P : C} (z : P ⟶ D) (b : P ⟶ (ihom A).obj X) :
    {γ : D ⟶ (ihom A).obj X // z ≫ γ = b} ≃
      {V : A ⟶ (ihom D).obj X //
        z ▷ A ≫ uncurry V = (β_ A P).inv ≫ uncurry b} := by
  let e : (D ⟶ (ihom A).obj X) ≃ (A ⟶ (ihom D).obj X) :=
    ((ihom.adjunction A).homEquiv D X).symm.trans
      (((β_ A D).homCongr (Iso.refl X)).trans ((ihom.adjunction D).homEquiv A X))
  refine e.subtypeEquiv (fun γ ↦ ?_)
  have he : uncurry (e γ) = (β_ A D).inv ≫ uncurry γ := by
    dsimp only [e, Equiv.trans_apply, Iso.homCongr, Iso.refl_hom, Category.comp_id]
    change uncurry (curry ((β_ A D).inv ≫ uncurry γ ≫ 𝟙 X)) = _
    rw [uncurry_curry, Category.comp_id]
  rw [he, ← Category.assoc, BraidedCategory.braiding_inv_naturality_left,
    Category.assoc, ← uncurry_natural_left, cancel_epi, uncurry_injective.eq_iff]

end CategoryTheory.MonoidalClosed
