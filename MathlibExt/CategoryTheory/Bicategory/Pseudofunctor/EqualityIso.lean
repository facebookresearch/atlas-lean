/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Whiskering and mapping complete equality isomorphisms

The equalities retain their actual endpoints and independent bicategory
universes. A weak pseudofunctor supplies the mapped identity law; no free
tricategory source or strict unit law is needed.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Bicategory

open Category

universe u v w

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The whole right whiskering of an equality Iso retains the same equality. -/
theorem whiskerRightIso_eqToIso {f g : a ⟶ b} (h : f = g) (k : b ⟶ c) :
    whiskerRightIso (eqToIso h) k = eqToIso (congrArg (fun f => f ≫ k) h) := by
  cases h
  apply Iso.ext
  simp

/-- The whole left whiskering of an equality Iso retains the same equality. -/
theorem whiskerLeftIso_eqToIso (f : a ⟶ b) {g k : b ⟶ c} (h : g = k) :
    whiskerLeftIso f (eqToIso h) = eqToIso (congrArg (fun g => f ≫ g) h) := by
  cases h
  apply Iso.ext
  simp


end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe uC vC wC uD vD wD uE vE wE

/-- Mapping a product of equality Isos uses the actual weak pseudofunctor's identity law. -/
theorem tensorEqualityIsos {C : Type uC} [Bicategory.{wC, vC} C]
    {D : Type uD} [Bicategory.{wD, vD} D] {E : Type uE} [Bicategory.{wE, vE} E]
    (P : C × D ⥤ᵖ E) {a b : C} {c d : D}
    {p p' : a ⟶ b} {q q' : c ⟶ d} (ep : p = p') (eq : q = q') :
    P.map₂Iso ((eqToIso ep).prod (eqToIso eq)) =
      eqToIso (congrArg₂
        (fun (ζ : a ⟶ b) (ξ : c ⟶ d) => P.map (Prod.mkHom (C := C) (D := D) ζ ξ)) ep eq) := by
  cases ep
  cases eq
  apply Iso.ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, eqToIso, eqToHom_refl]
  exact P.map₂_id (Prod.mkHom (C := C) (D := D) p q)

end CategoryTheory.Pseudofunctor
