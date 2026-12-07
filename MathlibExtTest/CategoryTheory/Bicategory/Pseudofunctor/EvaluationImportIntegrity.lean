/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Evaluation

/-!
# Binary evaluation and uncurrying through their public interface

All three bicategories have independent object, one-cell, and two-cell
universes. The one-cell convention is `η.app a ≫ G.map f`; the two-cell
convention and the original unit and compositor are retained. These clients
use only an ordinary import of the evaluator.
-/

namespace CategoryTheory.Pseudofunctor.EvaluationImportIntegrity

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

section Binary

example : (B ⥤ᵖ C) × B ⥤ᵖ C := eval

example (p : (B ⥤ᵖ C) × B) : eval.obj p = p.1.obj p.2 := eval_obj p

example {p q : (B ⥤ᵖ C) × B} (f : p ⟶ q) :
    eval.map f = f.1.app p.2 ≫ q.1.map f.2 := eval_map f

example {p q : (B ⥤ᵖ C) × B} {f g : p ⟶ q} (σ : f ⟶ g) :
    eval.map₂ σ = (σ.1.as.app p.2 ▷ q.1.map f.2) ≫
      (g.1.app p.2 ◁ q.1.map₂ σ.2) := eval_map₂ σ

example {p q : (B ⥤ᵖ C) × B} {f g : p ⟶ q} (σ : f ⟶ g) :
    eval.map₂ σ = (f.1.app p.2 ◁ q.1.map₂ σ.2) ≫
      (σ.1.as.app p.2 ▷ q.1.map g.2) := by
  rw [eval_map₂]
  exact (Bicategory.whisker_exchange _ _).symm

example (p : (B ⥤ᵖ C) × B) :
    eval.mapId p = (λ_ (p.1.map (𝟙 p.2))) ≪≫ p.1.mapId p.2 := rfl

example {p q r : (B ⥤ᵖ C) × B} (f : p ⟶ q) (g : q ⟶ r) :
    eval.mapComp f g = evalMapComp f g := rfl

example {p q : (B ⥤ᵖ C) × B} (f : p ⟶ q) :
    evalMap₂ (𝟙 f) = 𝟙 (evalMap f) := eval_map₂_id_law f

example {p q : (B ⥤ᵖ C) × B} {f g h : p ⟶ q} (σ : f ⟶ g) (τ : g ⟶ h) :
    evalMap₂ (σ ≫ τ) = evalMap₂ σ ≫ evalMap₂ τ := eval_map₂_comp_law σ τ

example {p q r : (B ⥤ᵖ C) × B} (f : p ⟶ q) {g h : q ⟶ r} (σ : g ⟶ h) :
    evalMap₂ (f ◁ σ) = (evalMapComp f g).hom ≫
      evalMap f ◁ evalMap₂ σ ≫ (evalMapComp f h).inv :=
  eval_map₂_whisker_left_law f σ

example {p q r : (B ⥤ᵖ C) × B} {f g : p ⟶ q} (σ : f ⟶ g) (h : q ⟶ r) :
    evalMap₂ (σ ▷ h) = (evalMapComp f h).hom ≫
      evalMap₂ σ ▷ evalMap h ≫ (evalMapComp g h).inv :=
  eval_map₂_whisker_right_law σ h

example {p q r s : (B ⥤ᵖ C) × B} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    evalMap₂ (α_ f g h).hom =
      (evalMapComp (f ≫ g) h).hom ≫ (evalMapComp f g).hom ▷ evalMap h ≫
        (α_ (evalMap f) (evalMap g) (evalMap h)).hom ≫
          evalMap f ◁ (evalMapComp g h).inv ≫ (evalMapComp f (g ≫ h)).inv :=
  eval_map₂_associator_law f g h

example {p q : (B ⥤ᵖ C) × B} (f : p ⟶ q) :
    evalMap₂ (λ_ f).hom =
      (evalMapComp (𝟙 p) f).hom ≫ (evalMapId p).hom ▷ evalMap f ≫
        (λ_ (evalMap f)).hom := eval_map₂_left_unitor_law f

example {p q : (B ⥤ᵖ C) × B} (f : p ⟶ q) :
    evalMap₂ (ρ_ f).hom =
      (evalMapComp f (𝟙 q)).hom ≫ evalMap f ◁ (evalMapId q).hom ≫
        (ρ_ (evalMap f)).hom := eval_map₂_right_unitor_law f

end Binary

section Uncurrying

variable (H : A ⥤ᵖ (B ⥤ᵖ C))

example : A × B ⥤ᵖ C := uncurry H

example : uncurry H = (prodMap H (Pseudofunctor.id B)).comp eval := rfl

example (p : A × B) : (uncurry H).obj p = (H.obj p.1).obj p.2 := uncurry_obj H p

example {p q : A × B} (f : p ⟶ q) :
    (uncurry H).map f = (H.map f.1).app p.2 ≫ (H.obj q.1).map f.2 := uncurry_map f

example {p q : A × B} {f g : p ⟶ q} (σ : f ⟶ g) :
    (uncurry H).map₂ σ =
      ((H.map₂ σ.1).as.app p.2 ▷ (H.obj q.1).map f.2) ≫
        ((H.map g.1).app p.2 ◁ (H.obj q.1).map₂ σ.2) := uncurry_map₂ σ

example (p : A × B) :
    ((uncurry H).mapId p).hom =
      eval.map₂ ((prodMap H (Pseudofunctor.id B)).mapId p).hom ≫
        (eval.mapId ((prodMap H (Pseudofunctor.id B)).obj p)).hom := uncurry_mapId_hom H p

example {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    ((uncurry H).mapComp f g).inv =
      (eval.mapComp ((prodMap H (Pseudofunctor.id B)).map f)
        ((prodMap H (Pseudofunctor.id B)).map g)).inv ≫
          eval.map₂ ((prodMap H (Pseudofunctor.id B)).mapComp f g).inv :=
  uncurry_mapComp_inv f g

end Uncurrying

end CategoryTheory.Pseudofunctor.EvaluationImportIntegrity
