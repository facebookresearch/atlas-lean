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

public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor
import MathlibExt.CategoryTheory.Transport

/-!
# Transporting full strong naturality through strict functors

The mapped naturality cells retain both equality-transport caps. These
lemmas derive all identity, composition and naturality formulas from the
actual input equations. The source and target bicategories have independent
universe triples.
-/

@[expose] public section

namespace CategoryTheory.GrayMonoidal.InternalHom.Transport

open Bicategory CategoryTheory.Gray

universe vTransportS wTransportS xTransportS vTransportT wTransportT xTransportT

variable {E : Type vTransportS} [Bicategory.{xTransportS, wTransportS} E]
  [Bicategory.Strict E]
  {E' : Type vTransportT} [Bicategory.{xTransportT, wTransportT} E']
  [Bicategory.Strict E'] {obj : E → E'}

omit [Bicategory.Strict E] [Bicategory.Strict E'] in
/-- Transport of `Trans.naturality_naturality` along `G`. -/
lemma post_naturality_naturality (G : StrictFunctor E E' obj)
    {x y w z : E} {p p' : x ⟶ y} (s : y ⟶ z) (t : x ⟶ w) {q q' : w ⟶ z}
    (β₁ : p ⟶ p') (β₂ : q ⟶ q') (n : p ≫ s ⟶ t ≫ q) (n' : p' ≫ s ⟶ t ≫ q')
    (h : (β₁ ▷ s) ≫ n' = n ≫ (t ◁ β₂)) :
    (G.map₂ β₁ ▷ G.map s) ≫
        (eqToHom (G.map_comp p' s).symm ≫ G.map₂ n' ≫ eqToHom (G.map_comp t q')) =
      (eqToHom (G.map_comp p s).symm ≫ G.map₂ n ≫ eqToHom (G.map_comp t q)) ≫
        (G.map t ◁ G.map₂ β₂) := by
  refine eqToHom_conj_inj (G.map_comp p s) (G.map_comp t q').symm ?_
  have hh := congrArg (fun u => G.map₂ u) h
  simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
    StrictFunctor.map₂_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at hh ⊢
  exact hh

omit [Bicategory.Strict E] [Bicategory.Strict E'] in
/-- Transport of `Modif.naturality` along `G`. -/
lemma post_modif_naturality (G : StrictFunctor E E' obj)
    {x y w z : E} (p : x ⟶ y) {s s' : y ⟶ z} {t t' : x ⟶ w} (q : w ⟶ z)
    (c : s ⟶ s') (d : t ⟶ t') (nσ : p ≫ s ⟶ t ≫ q) (nτ : p ≫ s' ⟶ t' ≫ q)
    (h : (p ◁ c) ≫ nτ = nσ ≫ (d ▷ q)) :
    (G.map p ◁ G.map₂ c) ≫
        (eqToHom (G.map_comp p s').symm ≫ G.map₂ nτ ≫ eqToHom (G.map_comp t' q)) =
      (eqToHom (G.map_comp p s).symm ≫ G.map₂ nσ ≫ eqToHom (G.map_comp t q)) ≫
        (G.map₂ d ▷ G.map q) := by
  refine eqToHom_conj_inj (G.map_comp p s) (G.map_comp t' q).symm ?_
  have hh := congrArg (fun u => G.map₂ u) h
  simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
    StrictFunctor.map₂_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at hh ⊢
  exact hh

omit [Bicategory.Strict E] [Bicategory.Strict E'] in
/-- Map an actual equality isomorphism through a strict functor and retain both endpoint caps. -/
lemma post_eqToIso_hom (G : StrictFunctor E E' obj)
    {x y : E} {f f' : x ⟶ y} (η : f ≅ f') {h : f = f'}
    (hη : η.hom = eqToHom h) {a b a' b' : obj x ⟶ obj y}
    (p : a = G.map f) (q : G.map f' = b)
    (p' : a = a') (h' : a' = b') (q' : b' = b) :
    (eqToIso p ≪≫ G.map₂Iso η ≪≫ eqToIso q).hom =
      eqToHom p' ≫ eqToHom h' ≫ eqToHom q' := by
  change eqToHom p ≫ G.map₂ η.hom ≫ eqToHom q =
    eqToHom p' ≫ eqToHom h' ≫ eqToHom q'
  rw [hη]
  cases h
  change eqToHom p ≫ G.map₂ (𝟙 f) ≫ eqToHom q =
    eqToHom p' ≫ eqToHom h' ≫ eqToHom q'
  rw [G.map₂_id]
  change eqToHom p ≫ eqToHom (rfl : G.map f = G.map f) ≫ eqToHom q =
    eqToHom p' ≫ eqToHom h' ≫ eqToHom q'
  simp only [eqToHom_trans]

omit [Bicategory.Strict E] [Bicategory.Strict E'] in
/-- Transport of `Trans.naturality_id` along `G`: both sides collapse to a single `eqToHom`. -/
lemma post_naturality_id (G : StrictFunctor E E' obj)
    {x y : E} {f f' : x ⟶ y} {n : f ⟶ f'} {h : f = f'} (hn : n = eqToHom h)
    {a b : obj x ⟶ obj y} (p : a = G.map f) (q : G.map f' = b) (r : a = b) :
    eqToHom p ≫ G.map₂ n ≫ eqToHom q = eqToHom r := by
  subst hn; cases h; simp

/-- Transport of `Trans.naturality_comp` along `G`. -/
lemma post_naturality_comp (G : StrictFunctor E E' obj)
    {x y z x' y' z' : E} (p : x ⟶ y) (r : y ⟶ z) (t : x ⟶ x') (t' : y ⟶ y') (t'' : z ⟶ z')
    (q : x' ⟶ y') (m : y' ⟶ z') {pr : x ⟶ z} (hp : pr = p ≫ r) {qm : x' ⟶ z'} (hq : qm = q ≫ m)
    (ng : p ≫ t' ⟶ t ≫ q) (nk : r ≫ t'' ⟶ t' ≫ m) (ngk : pr ≫ t'' ⟶ t ≫ qm)
    (hn : ngk = eqToHom (by rw [hp]; simp) ≫ (p ◁ nk) ≫ eqToHom (Category.assoc _ _ _).symm ≫
      (ng ▷ m) ≫ eqToHom (by rw [hq]; simp)) :
    eqToHom (G.map_comp pr t'').symm ≫ G.map₂ ngk ≫ eqToHom (G.map_comp t qm) =
      eqToHom (by rw [hp]; simp) ≫
        (G.map p ◁ (eqToHom (G.map_comp r t'').symm ≫ G.map₂ nk ≫ eqToHom (G.map_comp t' m))) ≫
        eqToHom (Category.assoc _ _ _).symm ≫
        ((eqToHom (G.map_comp p t').symm ≫ G.map₂ ng ≫ eqToHom (G.map_comp t q)) ▷ G.map m) ≫
        eqToHom (by rw [hq]; simp) := by
  subst hp; subst hq; subst hn
  simp only [StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft,
    StrictFunctor.map₂_whiskerRight, StrictFunctor.map₂_eqToHom, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Transport of `Trans.compNaturality` along `G` — the `map_comp` field of `ihomPost`. -/
lemma post_compNaturality (G : StrictFunctor E E' obj)
    {x y x₁ y₁ x₂ y₂ : E} (p : x ⟶ y) (s : x ⟶ x₁) (s' : y ⟶ y₁) (q : x₁ ⟶ y₁)
    (t : x₁ ⟶ x₂) (t' : y₁ ⟶ y₂) (r : x₂ ⟶ y₂)
    (n : p ≫ s' ⟶ s ≫ q) (m : q ≫ t' ⟶ t ≫ r) :
    eqToHom (G.map_comp p (s' ≫ t')).symm ≫
        G.map₂ ((α_ p s' t').inv ≫ (n ▷ t') ≫ (α_ s q t').hom ≫ (s ◁ m) ≫ (α_ s t r).inv) ≫
        eqToHom (G.map_comp (s ≫ t) r) =
      eqToHom (by simp) ≫
        ((α_ (G.map p) (G.map s') (G.map t')).inv ≫
          ((eqToHom (G.map_comp p s').symm ≫ G.map₂ n ≫ eqToHom (G.map_comp s q)) ▷ G.map t') ≫
          (α_ (G.map s) (G.map q) (G.map t')).hom ≫
          (G.map s ◁ (eqToHom (G.map_comp q t').symm ≫ G.map₂ m ≫ eqToHom (G.map_comp t r))) ≫
          (α_ (G.map s) (G.map t) (G.map r)).inv) ≫
        eqToHom (by simp) := by
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    StrictFunctor.map₂_comp, StrictFunctor.map₂_whiskerLeft, StrictFunctor.map₂_whiskerRight,
    StrictFunctor.map₂_eqToHom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

end CategoryTheory.GrayMonoidal.InternalHom.Transport
