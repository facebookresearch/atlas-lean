/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Strict.EqToHom

/-!
# Ordinary clients of strict equality transport

These clients retain the entire two-cell under left and right equality-induced
whiskering, including reversed target transport and the literal conjugation
formula with both endpoint equalities. The final client uses fresh universe levels.
-/

namespace CategoryTheory.Bicategory.StrictEqToHomTests

universe u v w uFresh vFresh wFresh

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

example {a b b' : C} {f g : a ⟶ b} (gamma : f ⟶ g) (h : b = b') :
    HEq (gamma ▷ eqToHom h) gamma :=
  whiskerRight_eqToHom_HEq gamma h

example {a a' b : C} (h : a = a') {f g : a' ⟶ b} (gamma : f ⟶ g) :
    HEq (eqToHom h ◁ gamma) gamma :=
  eqToHom_whiskerLeft_HEq h gamma

example {a b : C} {f g : a ⟶ b} (gamma : f ⟶ g) :
    HEq (gamma ▷ eqToHom (rfl : b = b)) gamma :=
  whiskerRight_eqToHom_HEq gamma rfl

example {a b : C} {f g : a ⟶ b} (gamma : f ⟶ g) :
    HEq (eqToHom (rfl : a = a) ◁ gamma) gamma :=
  eqToHom_whiskerLeft_HEq rfl gamma

example {a b b' : C} {f g : a ⟶ b'} (gamma : f ⟶ g) (h : b = b') :
    HEq (gamma ▷ eqToHom h.symm) gamma :=
  whiskerRight_eqToHom_HEq gamma h.symm

example {a a' b b' : C} (ha : a = a') (hb : b = b')
    {f' g' : a' ⟶ b'} (delta : f' ⟶ g') :
    HEq (eqToHom ha ◁ (delta ▷ eqToHom hb.symm)) delta :=
  (eqToHom_whiskerLeft_HEq ha (delta ▷ eqToHom hb.symm)).trans
    (whiskerRight_eqToHom_HEq delta hb.symm)

example {a a' b b' : C} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : f = eqToHom ha ≫ f' ≫ eqToHom hb.symm)
    (hg : g = eqToHom ha ≫ g' ≫ eqToHom hb.symm)
    {gamma : f ⟶ g} {delta : f' ⟶ g'} (hgamma : HEq gamma delta) :
    gamma = eqToHom hf ≫ (eqToHom ha ◁ (delta ▷ eqToHom hb.symm)) ≫ eqToHom hg.symm :=
  conjugateMorphism_eq_of_heq ha hb hf hg hgamma

example {a b : C} {f g f' g' : a ⟶ b}
    (hf : f = eqToHom (rfl : a = a) ≫ f' ≫ eqToHom (rfl : b = b))
    (hg : g = eqToHom (rfl : a = a) ≫ g' ≫ eqToHom (rfl : b = b))
    {gamma : f ⟶ g} {delta : f' ⟶ g'} (hgamma : HEq gamma delta) :
    gamma = eqToHom hf ≫
      (eqToHom (rfl : a = a) ◁ (delta ▷ eqToHom (rfl : b = b))) ≫ eqToHom hg.symm :=
  conjugateMorphism_eq_of_heq rfl rfl hf hg hgamma

example {D : Type uFresh} [Bicategory.{wFresh, vFresh} D] [Bicategory.Strict D]
    {a a' b b' : D} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : f = eqToHom ha ≫ f' ≫ eqToHom hb.symm)
    (hg : g = eqToHom ha ≫ g' ≫ eqToHom hb.symm)
    {gamma : f ⟶ g} {delta : f' ⟶ g'} (hgamma : HEq gamma delta) :
    gamma = eqToHom hf ≫ (eqToHom ha ◁ (delta ▷ eqToHom hb.symm)) ≫ eqToHom hg.symm :=
  conjugateMorphism_eq_of_heq ha hb hf hg hgamma

#print axioms CategoryTheory.Bicategory.whiskerRight_eqToHom_HEq
#print axioms CategoryTheory.Bicategory.eqToHom_whiskerLeft_HEq
#print axioms CategoryTheory.Bicategory.conjugateMorphism_eq_of_heq

end CategoryTheory.Bicategory.StrictEqToHomTests
