/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.InternalHom.SplitNaturality
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.InternalHom.Transport

/-!
# Ordinary imported clients for split cubical naturality and strict transport

The simultaneous equation is tested in both logical directions, with independent
source and target universe triples. The strict transport clients retain both endpoint
caps and the entire composition equations. These are lower coherence statements;
they do not construct a tensor, a bundled internal hom, or a closed adjunction.
-/

namespace CategoryTheory.GrayMonoidal.Tests.InternalHomLower

open Bicategory CategoryTheory.Gray

section SplitNaturality

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {obj : A → B → C} (F : CubicalData A B C obj)

-- These definitions and the logical equivalence do not require strictness.
example : GammaNatBeta F =
    (∀ {a a' : A} (f : a ⟶ a') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
      ((F.right a).map₂ β ▷ (F.left b').map f) ≫ (F.γ f g').hom =
        (F.γ f g).hom ≫ ((F.left b).map f ◁ (F.right a').map₂ β)) := rfl

example : GammaNatAlpha F =
    (∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} (g : b ⟶ b'),
      ((F.right a).map g ◁ (F.left b').map₂ α) ≫ (F.γ f' g).hom =
        (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g)) := rfl

example (hβ : GammaNatBeta F) (hα : GammaNatAlpha F)
    {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f')
    {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g') :
    ((F.right a).map₂ β ▷ (F.left b').map f) ≫
        ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
      (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
        ((F.left b).map f' ◁ (F.right a').map₂ β) :=
  gamma_naturality_of_split F hβ hα α β

example :
    (∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f')
        {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
      ((F.right a).map₂ β ▷ (F.left b').map f) ≫
          ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
        (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
          ((F.left b).map f' ◁ (F.right a').map₂ β)) ↔
      GammaNatBeta F ∧ GammaNatAlpha F :=
  gammaNat_iff_split F

variable (h : ∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f')
    {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
  ((F.right a).map₂ β ▷ (F.left b').map f) ≫
      ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
    (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
      ((F.left b).map f' ◁ (F.right a').map₂ β))

example : GammaNatBeta F := gammaNatBeta_of F h
example : GammaNatAlpha F := gammaNatAlpha_of F h

-- Source strictness is not needed to extract the two naturality fields.
example [Bicategory.Strict C] (hF : IsCubical F) :
    GammaNatBeta F ∧ GammaNatAlpha F :=
  hF.γ_naturality_of_split

end SplitNaturality

section Transport

open InternalHom.Transport

universe uS vS wS uT vT wT

variable {E : Type uS} [Bicategory.{wS, vS} E]
  {E' : Type uT} [Bicategory.{wT, vT} E']
  {obj : E → E'} (G : StrictFunctor E E' obj)

-- The first four transport equations need no strictness instances.
example {x y w z : E} {p p' : x ⟶ y} (s : y ⟶ z) (t : x ⟶ w)
    {q q' : w ⟶ z} (β₁ : p ⟶ p') (β₂ : q ⟶ q')
    (n : p ≫ s ⟶ t ≫ q) (n' : p' ≫ s ⟶ t ≫ q')
    (h : (β₁ ▷ s) ≫ n' = n ≫ (t ◁ β₂)) :
    (G.map₂ β₁ ▷ G.map s) ≫
        (eqToHom (G.map_comp p' s).symm ≫ G.map₂ n' ≫ eqToHom (G.map_comp t q')) =
      (eqToHom (G.map_comp p s).symm ≫ G.map₂ n ≫ eqToHom (G.map_comp t q)) ≫
        (G.map t ◁ G.map₂ β₂) :=
  post_naturality_naturality G s t β₁ β₂ n n' h

example {x y w z : E} (p : x ⟶ y) {s s' : y ⟶ z} {t t' : x ⟶ w} (q : w ⟶ z)
    (c : s ⟶ s') (d : t ⟶ t') (nσ : p ≫ s ⟶ t ≫ q) (nτ : p ≫ s' ⟶ t' ≫ q)
    (h : (p ◁ c) ≫ nτ = nσ ≫ (d ▷ q)) :
    (G.map p ◁ G.map₂ c) ≫
        (eqToHom (G.map_comp p s').symm ≫ G.map₂ nτ ≫ eqToHom (G.map_comp t' q)) =
      (eqToHom (G.map_comp p s).symm ≫ G.map₂ nσ ≫ eqToHom (G.map_comp t q)) ≫
        (G.map₂ d ▷ G.map q) :=
  post_modif_naturality G p q c d nσ nτ h

example {x y : E} {f f' : x ⟶ y} (η : f ≅ f') {h : f = f'}
    (hη : η.hom = eqToHom h) {a b a' b' : obj x ⟶ obj y}
    (p : a = G.map f) (q : G.map f' = b)
    (p' : a = a') (h' : a' = b') (q' : b' = b) :
    (eqToIso p ≪≫ G.map₂Iso η ≪≫ eqToIso q).hom =
      eqToHom p' ≫ eqToHom h' ≫ eqToHom q' :=
  post_eqToIso_hom G η hη p q p' h' q'

example {x y : E} {f f' : x ⟶ y} {n : f ⟶ f'} {h : f = f'}
    (hn : n = eqToHom h) {a b : obj x ⟶ obj y}
    (p : a = G.map f) (q : G.map f' = b) (r : a = b) :
    eqToHom p ≫ G.map₂ n ≫ eqToHom q = eqToHom r :=
  post_naturality_id G hn p q r

variable [Bicategory.Strict E] [Bicategory.Strict E']

example {x y z x' y' z' : E} (p : x ⟶ y) (r : y ⟶ z)
    (t : x ⟶ x') (t' : y ⟶ y') (t'' : z ⟶ z') (q : x' ⟶ y') (m : y' ⟶ z')
    {pr : x ⟶ z} (hp : pr = p ≫ r) {qm : x' ⟶ z'} (hq : qm = q ≫ m)
    (ng : p ≫ t' ⟶ t ≫ q) (nk : r ≫ t'' ⟶ t' ≫ m) (ngk : pr ≫ t'' ⟶ t ≫ qm)
    (hn : ngk = eqToHom (by rw [hp]; simp) ≫ (p ◁ nk) ≫
      eqToHom (Category.assoc _ _ _).symm ≫ (ng ▷ m) ≫ eqToHom (by rw [hq]; simp)) :
    eqToHom (G.map_comp pr t'').symm ≫ G.map₂ ngk ≫ eqToHom (G.map_comp t qm) =
      eqToHom (by rw [hp]; simp) ≫
        (G.map p ◁
          (eqToHom (G.map_comp r t'').symm ≫ G.map₂ nk ≫ eqToHom (G.map_comp t' m))) ≫
        eqToHom (Category.assoc _ _ _).symm ≫
        ((eqToHom (G.map_comp p t').symm ≫ G.map₂ ng ≫ eqToHom (G.map_comp t q)) ▷ G.map m) ≫
        eqToHom (by rw [hq]; simp) :=
  post_naturality_comp G p r t t' t'' q m hp hq ng nk ngk hn

example {x y x₁ y₁ x₂ y₂ : E} (p : x ⟶ y) (s : x ⟶ x₁) (s' : y ⟶ y₁)
    (q : x₁ ⟶ y₁) (t : x₁ ⟶ x₂) (t' : y₁ ⟶ y₂) (r : x₂ ⟶ y₂)
    (n : p ≫ s' ⟶ s ≫ q) (m : q ≫ t' ⟶ t ≫ r) :
    eqToHom (G.map_comp p (s' ≫ t')).symm ≫
        G.map₂ ((α_ p s' t').inv ≫ (n ▷ t') ≫ (α_ s q t').hom ≫
          (s ◁ m) ≫ (α_ s t r).inv) ≫
        eqToHom (G.map_comp (s ≫ t) r) =
      eqToHom (by simp) ≫
        ((α_ (G.map p) (G.map s') (G.map t')).inv ≫
          ((eqToHom (G.map_comp p s').symm ≫ G.map₂ n ≫
            eqToHom (G.map_comp s q)) ▷ G.map t') ≫
          (α_ (G.map s) (G.map q) (G.map t')).hom ≫
          (G.map s ◁ (eqToHom (G.map_comp q t').symm ≫ G.map₂ m ≫
            eqToHom (G.map_comp t r))) ≫
          (α_ (G.map s) (G.map t) (G.map r)).inv) ≫
        eqToHom (by simp) :=
  post_compNaturality G p s s' q t t' r n m

end Transport

end CategoryTheory.GrayMonoidal.Tests.InternalHomLower

#print axioms CategoryTheory.Gray.gamma_naturality_of_split
#print axioms CategoryTheory.Gray.gammaNatBeta_of
#print axioms CategoryTheory.Gray.gammaNatAlpha_of
#print axioms CategoryTheory.Gray.gammaNat_iff_split
#print axioms CategoryTheory.Gray.IsCubical.γ_naturality_of_split
#print axioms CategoryTheory.GrayMonoidal.InternalHom.Transport.post_naturality_naturality
#print axioms CategoryTheory.GrayMonoidal.InternalHom.Transport.post_modif_naturality
#print axioms CategoryTheory.GrayMonoidal.InternalHom.Transport.post_eqToIso_hom
#print axioms CategoryTheory.GrayMonoidal.InternalHom.Transport.post_naturality_id
#print axioms CategoryTheory.GrayMonoidal.InternalHom.Transport.post_naturality_comp
#print axioms CategoryTheory.GrayMonoidal.InternalHom.Transport.post_compNaturality
