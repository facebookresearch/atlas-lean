/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import Mathlib.Tactic.CategoryTheory.BicategoricalComp
public import MathlibExt.CategoryTheory.Transport

/-!
# `Coop` coherence bridge for associativity

The `BicategoricalCoherence` instances build composites with identity
padding (`𝟙 ≫ (α_ …).hom` vs `(α_ …).hom ≫ 𝟙`).  In `Coop X` the
reversed vertical composition puts the padding on the other side.
Unfolding the instances by their `@[simps]` lemmas and cancelling the
padding exposes definitional equality of the underlying associators.

## Main results

* `Coop.coherence_assoc` – the associativity coherence iso in `Coop X`
  is definitionally `X`'s, up to `Coop.toB`.
* `Coop.fullPasting₂_heq` / `groupedPasting₃_heq` – now short wrappers around
  the canonical generic lemmas `CategoryTheory.fullPasting₂_heq` and
  `CategoryTheory.groupedPasting₃_heq` housed in
  `MathlibExt.CategoryTheory.Transport`. These wrappers are preserved for
  downstream compatibility so existing imports continue to elaborate via
  `CategoryTheory.Coop`.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

namespace Coop

variable {X : Type u} [Bicategory.{w, v} X]

/-- **The coherence bridge.**  At the one shape `leftZigzag` uses, `Coop X`'s
structural isomorphism is `X`'s.

The proof unfolds every `BicategoricalCoherence` instance by its `@[simps]`
lemma, cancels the identity padding, and finishes by `rfl` on the associators. -/
theorem coherence_assoc {x y z w : Coop X} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    (⊗𝟙 : ((p ≫ q) ≫ r : x ⟶ w) ≅ (p ≫ q ≫ r)).hom
      = (⊗𝟙 : ((toB r ≫ toB q) ≫ toB p : unob w ⟶ unob x)
          ≅ (toB r ≫ toB q ≫ toB p)).hom := by
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerRight_iso, whiskerRightIso_hom,
    Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom, Category.comp_id] <;> rfl

/-- Transport an isomorphism of 2-cells across `Coop`: since the hom category of
`Coop X` is the opposite of `X`'s, an iso `f ≅ g` in `a ⟶ b` is an iso
`toB g ≅ toB f` in `X`. -/
def homIso {a b : Coop X} {f g : a ⟶ b} (e : f ≅ g) : toB g ≅ toB f where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Transport a reverse associativity coherence with an explicit source across
`Coop`.

The transported inner coherence is supplied separately.  Its target is kept
explicit: the reversed associator lands at the canonical left-associated
composite, and only then is the supplied coherence applied.  Thus using this
lemma does not require identifying the explicit endpoint with a canonical
bracketing. -/
theorem homIso_assoc'_hom
    {x y z t : Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) (i : x ⟶ t)
    (c : BicategoricalCoherence i (p ≫ q ≫ r))
    (p' : unob y ⟶ unob x) (q' : unob z ⟶ unob y)
    (r' : unob t ⟶ unob z)
    (hp : toB p = p') (hq : toB q = q') (hr : toB r = r')
    (c' : BicategoricalCoherence
      ((r' ≫ q') ≫ p') (toB i))
    (hc : HEq ((homIso c.iso).hom) c'.iso.hom) :
    HEq
      ((homIso
        (@BicategoricalCoherence.assoc' (Coop X) bicategory
          x y z t p q r i c).iso).hom)
      (((⊗𝟙 : (r' ≫ q' ≫ p') ≅ ((r' ≫ q') ≫ p')) ≪≫
        c'.iso).hom) := by
  subst p'
  subst q'
  subst r'
  have hc' : (homIso c.iso).hom = c'.iso.hom := eq_of_heq hc
  refine (show HEq _
    ((α_ (toB r) (toB q) (toB p)).inv ≫
      (homIso c.iso).hom) from ?_).trans ?_
  · rfl
  · exact heq_of_eq (by rw [hc']; simp)

/-- Transport an associativity coherence with an explicit target across
`Coop`.

After reversing the inner coherence, the reversed-factor associator is applied
on the right.  The explicit target is never identified with a canonical
bracketing. -/
theorem homIso_assoc_hom
    {x y z t : Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) (i : x ⟶ t)
    (c : BicategoricalCoherence (p ≫ q ≫ r) i)
    (p' : unob y ⟶ unob x) (q' : unob z ⟶ unob y)
    (r' : unob t ⟶ unob z)
    (hp : toB p = p') (hq : toB q = q') (hr : toB r = r')
    (c' : BicategoricalCoherence (toB i) ((r' ≫ q') ≫ p'))
    (hc : HEq ((homIso c.iso).hom) c'.iso.hom) :
    HEq
      ((homIso
        (@BicategoricalCoherence.assoc (Coop X) bicategory
          x y z t p q r i c).iso).hom)
      ((c'.iso ≪≫
        (⊗𝟙 : ((r' ≫ q') ≫ p') ≅ (r' ≫ q' ≫ p'))).hom) := by
  subst p'
  subst q'
  subst r'
  have hc' : (homIso c.iso).hom = c'.iso.hom := eq_of_heq hc
  refine (show HEq _
    ((homIso c.iso).hom ≫
      (α_ (toB r) (toB q) (toB p)).hom) from ?_).trans ?_
  · rfl
  · exact heq_of_eq (by rw [hc']; simp)

/-- Transport a reverse associativity coherence across `Coop`, with both
endpoints of the transported inner coherence given explicitly. -/
theorem homIso_assoc'_hom_of_eq
    {x y z t : Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) (i : x ⟶ t)
    (c : BicategoricalCoherence i (p ≫ q ≫ r))
    (p' : unob y ⟶ unob x) (q' : unob z ⟶ unob y)
    (r' : unob t ⟶ unob z) (i' : unob t ⟶ unob x)
    (hp : toB p = p') (hq : toB q = q') (hr : toB r = r')
    (hi : toB i = i')
    (c' : BicategoricalCoherence ((r' ≫ q') ≫ p') i')
    (hc : HEq ((homIso c.iso).hom) c'.iso.hom) :
    HEq
      ((homIso
        (@BicategoricalCoherence.assoc' (Coop X) bicategory
          x y z t p q r i c).iso).hom)
      (((⊗𝟙 : (r' ≫ q' ≫ p') ≅ ((r' ≫ q') ≫ p')) ≪≫
        c'.iso).hom) := by
  subst p'
  subst q'
  subst r'
  subst i'
  exact homIso_assoc'_hom p q r i c _ _ _ rfl rfl rfl c' hc

/-- Transport an associativity coherence across `Coop`, with both endpoints
of the transported inner coherence given explicitly. -/
theorem homIso_assoc_hom_of_eq
    {x y z t : Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) (i : x ⟶ t)
    (c : BicategoricalCoherence (p ≫ q ≫ r) i)
    (p' : unob y ⟶ unob x) (q' : unob z ⟶ unob y)
    (r' : unob t ⟶ unob z) (i' : unob t ⟶ unob x)
    (hp : toB p = p') (hq : toB q = q') (hr : toB r = r')
    (hi : toB i = i')
    (c' : BicategoricalCoherence i' ((r' ≫ q') ≫ p'))
    (hc : HEq ((homIso c.iso).hom) c'.iso.hom) :
    HEq
      ((homIso
        (@BicategoricalCoherence.assoc (Coop X) bicategory
          x y z t p q r i c).iso).hom)
      ((c'.iso ≪≫
        (⊗𝟙 : ((r' ≫ q') ≫ p') ≅ (r' ≫ q' ≫ p'))).hom) := by
  subst p'
  subst q'
  subst r'
  subst i'
  exact homIso_assoc_hom p q r i c _ _ _ rfl rfl rfl c' hc

/-- `homIso` turns a bicategorical composition in `Coop X` into the reversed
composition in `X`, with the coherence factor in the middle. -/
theorem homIso_bicategoricalIsoComp {a b : Coop X} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] (e : f ≅ g) (k : h ≅ i) :
    homIso (e ≪⊗≫ k) =
      homIso k ≪≫ homIso (⊗𝟙 : g ≅ h) ≪≫ homIso e := by
  apply Iso.ext
  dsimp only [bicategoricalIsoComp, Iso.trans_hom, homIso,
    CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  exact Category.assoc _ _ _

/-- `homIso` sends the identity iso to the identity iso. -/
@[simp] theorem homIso_refl {a b : Coop X} (f : a ⟶ b) :
    homIso (Iso.refl f) = Iso.refl (toB f) := rfl

/-- `homIso` exchanges right whiskering in `Coop X` for left whiskering in `X`. -/
@[simp] theorem homIso_whiskerRight {a b c : Coop X} {f g : a ⟶ b}
    (e : f ≅ g) (h : b ⟶ c) :
    homIso (whiskerRightIso e h) =
      whiskerLeftIso (toB h) (homIso e) := rfl

/-- Transport a right-whiskered identity isomorphism across `Coop`, with the
two reversed factors named explicitly. -/
theorem homIso_whiskerRight_refl_hom_of_eq
    {x y z : Coop X} (p : x ⟶ y) (h : y ⟶ z)
    (p' : unob y ⟶ unob x) (h' : unob z ⟶ unob y)
    (hp : toB p = p') (hh : toB h = h') :
    HEq
      ((homIso (whiskerRightIso (Iso.refl p) h)).hom)
      ((Iso.refl (h' ≫ p')).hom) := by
  subst p'
  subst h'
  rw [homIso_whiskerRight, homIso_refl]
  simp

/-- `homIso` exchanges left whiskering in `Coop X` for right whiskering in `X`. -/
@[simp] theorem homIso_whiskerLeft {a b c : Coop X} (f : a ⟶ b)
    {g h : b ⟶ c} (e : g ≅ h) :
    homIso (whiskerLeftIso f e) =
      whiskerRightIso (homIso e) (toB f) := rfl

/-- `homIso` reverses a left-whisker/right-whisker nest in one step. -/
theorem homIso_whiskerLeft_whiskerRight
    {a b c d : Coop X} (f : a ⟶ b) {g h : b ⟶ c}
    (e : g ≅ h) (k : c ⟶ d) :
    homIso (whiskerLeftIso f (whiskerRightIso e k)) =
      whiskerRightIso (whiskerLeftIso (toB k) (homIso e)) (toB f) := by
  rw [homIso_whiskerLeft, homIso_whiskerRight]

/-- Transport a five-part categorical pasting with two non-structural cells.

Compatibility wrapper around `CategoryTheory.fullPasting₂_heq` whose canonical
home is `MathlibExt.CategoryTheory.Transport`. Preserved so old import
`CategoryTheory.Coop.fullPasting₂_heq` continues to elaborate. -/
theorem fullPasting₂_heq
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ X₃ X₄ X₅ : C}
    {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
    (h₃ : X₃ = Y₃) (h₄ : X₄ = Y₄) (h₅ : X₅ = Y₅)
    {c₀ : X₀ ⟶ X₁} {u₁ : X₁ ⟶ X₂} {c₁ : X₂ ⟶ X₃}
    {u₂ : X₃ ⟶ X₄} {c₂ : X₄ ⟶ X₅}
    {d₀ : Y₀ ⟶ Y₁} {v₁ : Y₁ ⟶ Y₂} {d₁ : Y₂ ⟶ Y₃}
    {v₂ : Y₃ ⟶ Y₄} {d₂ : Y₄ ⟶ Y₅}
    (hc₀ : HEq c₀ d₀) (hu₁ : HEq u₁ v₁) (hc₁ : HEq c₁ d₁)
    (hu₂ : HEq u₂ v₂) (hc₂ : HEq c₂ d₂) :
    HEq (c₀ ≫ u₁ ≫ c₁ ≫ u₂ ≫ c₂)
      (d₀ ≫ v₁ ≫ d₁ ≫ v₂ ≫ d₂) :=
  CategoryTheory.fullPasting₂_heq h₀ h₁ h₂ h₃ h₄ h₅ hc₀ hu₁ hc₁ hu₂ hc₂

/-- Transport three already-grouped packets of a categorical pasting.

Compatibility wrapper around `CategoryTheory.groupedPasting₃_heq` whose canonical
home is `MathlibExt.CategoryTheory.Transport`. -/
theorem groupedPasting₃_heq
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ X₃ : C} {Y₀ Y₁ Y₂ Y₃ : C}
    (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁)
    (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
    {p₀ : X₀ ⟶ X₁} {p₁ : X₁ ⟶ X₂} {p₂ : X₂ ⟶ X₃}
    {q₀ : Y₀ ⟶ Y₁} {q₁ : Y₁ ⟶ Y₂} {q₂ : Y₂ ⟶ Y₃}
    (hp₀ : HEq p₀ q₀) (hp₁ : HEq p₁ q₁) (hp₂ : HEq p₂ q₂) :
    HEq (p₀ ≫ p₁ ≫ p₂) (q₀ ≫ q₁ ≫ q₂) :=
  CategoryTheory.groupedPasting₃_heq h₀ h₁ h₂ h₃ hp₀ hp₁ hp₂

end Coop

end CategoryTheory
