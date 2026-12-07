/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityIso

/-!
# Ordinary client for complete equality isomorphisms

Each example applies an exported statement at arbitrary endpoints, so the
independent bicategory universes are retained and the product case keeps the
weak pseudofunctor hypothesis of the original lemma. No statement is restated
in a weaker form and no proof is reproduced here.
-/

universe u v w uC vC wC uD vD wD uE vE wE

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory

example {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f g : a ⟶ b} (h : f = g) (k : b ⟶ c) :
    whiskerRightIso (eqToIso h) k = eqToIso (congrArg (fun f => f ≫ k) h) :=
  whiskerRightIso_eqToIso h k

example {B : Type u} [Bicategory.{w, v} B] {a b c : B} (f : a ⟶ b) {g k : b ⟶ c} (h : g = k) :
    whiskerLeftIso f (eqToIso h) = eqToIso (congrArg (fun g => f ≫ g) h) :=
  whiskerLeftIso_eqToIso f h

example {C : Type uC} [Bicategory.{wC, vC} C] {D : Type uD} [Bicategory.{wD, vD} D]
    {E : Type uE} [Bicategory.{wE, vE} E] (P : C × D ⥤ᵖ E) {a b : C} {c d : D}
    {p p' : a ⟶ b} {q q' : c ⟶ d} (ep : p = p') (eq : q = q') :
    P.map₂Iso ((eqToIso ep).prod (eqToIso eq)) =
      eqToIso (congrArg₂
        (fun (ζ : a ⟶ b) (ξ : c ⟶ d) => P.map (Prod.mkHom (C := C) (D := D) ζ ξ)) ep eq) :=
  CategoryTheory.Pseudofunctor.tensorEqualityIsos P ep eq

#print axioms CategoryTheory.Bicategory.whiskerRightIso_eqToIso
#print axioms CategoryTheory.Bicategory.whiskerLeftIso_eqToIso
#print axioms CategoryTheory.Pseudofunctor.tensorEqualityIsos
