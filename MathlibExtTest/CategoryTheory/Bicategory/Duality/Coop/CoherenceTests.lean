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

import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence
/-!
# `Coop` coherence regression checks

Regression and elaboration tests for the `Coop` coherence bridges
`homIso_assoc'_hom`, `homIso_assoc_hom`, `homIso_whiskerRight_refl_hom_of_eq`,
`homIso_whiskerLeft_whiskerRight`, `fullPasting₂_heq`, and `groupedPasting₃_heq`.

These are not public classification theorems; they only guard the
`Coop` transport layer against defeq drift.
-/

namespace CategoryTheory.Coop.CoherenceTests

open CategoryTheory
open Bicategory

universe w v u

variable {X : Type u} [Bicategory.{w, v} X]
variable {x y z t : CategoryTheory.Coop X}
variable (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) (i : x ⟶ t)
variable (c : BicategoricalCoherence i (p ≫ q ≫ r))
variable (p' : CategoryTheory.Coop.unob y ⟶ CategoryTheory.Coop.unob x)
variable (q' : CategoryTheory.Coop.unob z ⟶ CategoryTheory.Coop.unob y)
variable (r' : CategoryTheory.Coop.unob t ⟶ CategoryTheory.Coop.unob z)
variable (c' : BicategoricalCoherence
  ((r' ≫ q') ≫ p')
  (CategoryTheory.Coop.toB i))

example (hp : CategoryTheory.Coop.toB p = p')
    (hq : CategoryTheory.Coop.toB q = q')
    (hr : CategoryTheory.Coop.toB r = r')
    (hc : HEq ((CategoryTheory.Coop.homIso c.iso).hom) c'.iso.hom) :
    HEq
      ((CategoryTheory.Coop.homIso
        (@BicategoricalCoherence.assoc' (CategoryTheory.Coop X)
          CategoryTheory.Coop.bicategory x y z t p q r i c).iso).hom)
      (((⊗𝟙 : (r' ≫ q' ≫ p') ≅ ((r' ≫ q') ≫ p')) ≪≫
        c'.iso).hom) :=
  CategoryTheory.Coop.homIso_assoc'_hom
    p q r i c p' q' r' hp hq hr c' hc

variable (cA : BicategoricalCoherence (p ≫ q ≫ r) i)
variable (cA' : BicategoricalCoherence
  (CategoryTheory.Coop.toB i) ((r' ≫ q') ≫ p'))

example (hp : CategoryTheory.Coop.toB p = p')
    (hq : CategoryTheory.Coop.toB q = q')
    (hr : CategoryTheory.Coop.toB r = r')
    (hc : HEq ((CategoryTheory.Coop.homIso cA.iso).hom) cA'.iso.hom) :
    HEq
      ((CategoryTheory.Coop.homIso
        (@BicategoricalCoherence.assoc (CategoryTheory.Coop X)
          CategoryTheory.Coop.bicategory x y z t p q r i cA).iso).hom)
      ((cA'.iso ≪≫ (⊗𝟙 : ((r' ≫ q') ≫ p') ≅
        (r' ≫ q' ≫ p'))).hom) :=
  CategoryTheory.Coop.homIso_assoc_hom
    p q r i cA p' q' r' hp hq hr cA' hc

variable (i' : CategoryTheory.Coop.unob t ⟶ CategoryTheory.Coop.unob x)
variable (cE' : BicategoricalCoherence ((r' ≫ q') ≫ p') i')

example (hp : CategoryTheory.Coop.toB p = p')
    (hq : CategoryTheory.Coop.toB q = q')
    (hr : CategoryTheory.Coop.toB r = r')
    (hi : CategoryTheory.Coop.toB i = i')
    (hc : HEq ((CategoryTheory.Coop.homIso c.iso).hom) cE'.iso.hom) :
    HEq
      ((CategoryTheory.Coop.homIso
        (@BicategoricalCoherence.assoc' (CategoryTheory.Coop X)
          CategoryTheory.Coop.bicategory x y z t p q r i c).iso).hom)
      (((⊗𝟙 : (r' ≫ q' ≫ p') ≅ ((r' ≫ q') ≫ p')) ≪≫
        cE'.iso).hom) :=
  CategoryTheory.Coop.homIso_assoc'_hom_of_eq
    p q r i c p' q' r' i' hp hq hr hi cE' hc

variable (cAE' : BicategoricalCoherence i' ((r' ≫ q') ≫ p'))

example (hp : CategoryTheory.Coop.toB p = p')
    (hq : CategoryTheory.Coop.toB q = q')
    (hr : CategoryTheory.Coop.toB r = r')
    (hi : CategoryTheory.Coop.toB i = i')
    (hc : HEq ((CategoryTheory.Coop.homIso cA.iso).hom) cAE'.iso.hom) :
    HEq
      ((CategoryTheory.Coop.homIso
        (@BicategoricalCoherence.assoc (CategoryTheory.Coop X)
          CategoryTheory.Coop.bicategory x y z t p q r i cA).iso).hom)
      ((cAE'.iso ≪≫ (⊗𝟙 : ((r' ≫ q') ≫ p') ≅
        (r' ≫ q' ≫ p'))).hom) :=
  CategoryTheory.Coop.homIso_assoc_hom_of_eq
    p q r i cA p' q' r' i' hp hq hr hi cAE' hc

example (hp : CategoryTheory.Coop.toB p = p')
    (hq : CategoryTheory.Coop.toB q = q') :
    HEq
      ((CategoryTheory.Coop.homIso
        (whiskerRightIso (Iso.refl p) q)).hom)
      ((Iso.refl (q' ≫ p')).hom) :=
  CategoryTheory.Coop.homIso_whiskerRight_refl_hom_of_eq
    p q p' q' hp hq

section NestedWhisker

variable {a b c d : CategoryTheory.Coop X} (f : a ⟶ b)
variable {g h : b ⟶ c} (e : g ≅ h) (k : c ⟶ d)

example :
    CategoryTheory.Coop.homIso (whiskerLeftIso f (whiskerRightIso e k)) =
      whiskerRightIso
        (whiskerLeftIso (CategoryTheory.Coop.toB k)
          (CategoryTheory.Coop.homIso e))
        (CategoryTheory.Coop.toB f) :=
  CategoryTheory.Coop.homIso_whiskerLeft_whiskerRight f e k

end NestedWhisker

section FullPasting

variable {C : Type u} [Category.{v} C]
variable {X₀ X₁ X₂ X₃ X₄ X₅ : C}
variable {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
variable (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
variable (h₃ : X₃ = Y₃) (h₄ : X₄ = Y₄) (h₅ : X₅ = Y₅)
variable {c₀ : X₀ ⟶ X₁} {u₁ : X₁ ⟶ X₂} {c₁ : X₂ ⟶ X₃}
variable {u₂ : X₃ ⟶ X₄} {c₂ : X₄ ⟶ X₅}
variable {d₀ : Y₀ ⟶ Y₁} {v₁ : Y₁ ⟶ Y₂} {d₁ : Y₂ ⟶ Y₃}
variable {v₂ : Y₃ ⟶ Y₄} {d₂ : Y₄ ⟶ Y₅}

example (hc₀ : HEq c₀ d₀) (hu₁ : HEq u₁ v₁) (hc₁ : HEq c₁ d₁)
    (hu₂ : HEq u₂ v₂) (hc₂ : HEq c₂ d₂) :
    HEq (c₀ ≫ u₁ ≫ c₁ ≫ u₂ ≫ c₂)
      (d₀ ≫ v₁ ≫ d₁ ≫ v₂ ≫ d₂) :=
  CategoryTheory.Coop.fullPasting₂_heq
    h₀ h₁ h₂ h₃ h₄ h₅ hc₀ hu₁ hc₁ hu₂ hc₂

end FullPasting

section GroupedPasting

variable {C : Type u} [Category.{v} C]
variable {X₀ X₁ X₂ X₃ : C} {Y₀ Y₁ Y₂ Y₃ : C}
variable (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁)
variable (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
variable {p₀ : X₀ ⟶ X₁} {p₁ : X₁ ⟶ X₂} {p₂ : X₂ ⟶ X₃}
variable {q₀ : Y₀ ⟶ Y₁} {q₁ : Y₁ ⟶ Y₂} {q₂ : Y₂ ⟶ Y₃}

example (hp₀ : HEq p₀ q₀) (hp₁ : HEq p₁ q₁) (hp₂ : HEq p₂ q₂) :
    HEq (p₀ ≫ p₁ ≫ p₂) (q₀ ≫ q₁ ≫ q₂) :=
  CategoryTheory.Coop.groupedPasting₃_heq h₀ h₁ h₂ h₃ hp₀ hp₁ hp₂

end GroupedPasting

#print axioms CategoryTheory.Coop.homIso_assoc'_hom
#print axioms CategoryTheory.Coop.homIso_assoc_hom
#print axioms CategoryTheory.Coop.homIso_assoc'_hom_of_eq
#print axioms CategoryTheory.Coop.homIso_assoc_hom_of_eq
#print axioms CategoryTheory.Coop.homIso_whiskerRight_refl_hom_of_eq
#print axioms CategoryTheory.Coop.homIso_whiskerLeft_whiskerRight
#print axioms CategoryTheory.Coop.fullPasting₂_heq
#print axioms CategoryTheory.Coop.groupedPasting₃_heq

end CategoryTheory.Coop.CoherenceTests
