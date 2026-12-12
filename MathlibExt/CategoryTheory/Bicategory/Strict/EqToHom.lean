/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.EqToHom

/-! Exact equality transports of 2-cell whiskering in an arbitrary strict bicategory. -/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Right whiskering by a transported identity retains the entire original 2-cell. -/
theorem whiskerRight_eqToHom_HEq {a b b' : C} {f g : a ⟶ b}
    (gamma : f ⟶ g) (h : b = b') : HEq (gamma ▷ eqToHom h) gamma := by
  cases h
  simp only [eqToHom_refl, whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

/-- Left whiskering by a transported identity retains the entire original 2-cell. -/
theorem eqToHom_whiskerLeft_HEq {a a' b : C} (h : a = a') {f g : a' ⟶ b}
    (gamma : f ⟶ g) : HEq (eqToHom h ◁ gamma) gamma := by
  cases h
  simp only [eqToHom_refl, id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

/-- A full 2-cell HEq and the two exact endpoint equations give its strict conjugation formula. -/
theorem conjugateMorphism_eq_of_heq {a a' b b' : C} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : f = eqToHom ha ≫ f' ≫ eqToHom hb.symm)
    (hg : g = eqToHom ha ≫ g' ≫ eqToHom hb.symm)
    {gamma : f ⟶ g} {delta : f' ⟶ g'} (hgamma : HEq gamma delta) :
    gamma = eqToHom hf ≫ (eqToHom ha ◁ (delta ▷ eqToHom hb.symm)) ≫ eqToHom hg.symm := by
  let psi := eqToHom ha ◁ (delta ▷ eqToHom hb.symm)
  have hpsi : HEq psi delta :=
    (eqToHom_whiskerLeft_HEq ha (delta ▷ eqToHom hb.symm)).trans
      (whiskerRight_eqToHom_HEq delta hb.symm)
  exact (conj_eqToHom_iff_heq gamma psi hf hg).2 (hgamma.trans hpsi.symm)

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.whiskerRight_eqToHom_HEq
#print axioms CategoryTheory.Bicategory.eqToHom_whiskerLeft_HEq
#print axioms CategoryTheory.Bicategory.conjugateMorphism_eq_of_heq
