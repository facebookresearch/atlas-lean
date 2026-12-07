/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! Whole four-factor unit word coherence with an arbitrary invertible loop comparison. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The whole four-factor word keeps its structural source grouping. -/
def fourWordSourceFrame {a b c d e : B} (p : a ⟶ b) (q : b ⟶ c)
    (r : c ⟶ d) (s : d ⟶ e) : p ≫ q ≫ r ≫ s ≅ ((p ≫ q) ≫ r) ≫ s := ⊗𝟙

/-- The complete right-whiskered unit word retains the supplied loop Iso. -/
def rightUnitWord {a b c d : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ a)
    (s : a ⟶ d) (E : p ≫ q ≫ r ≅ 𝟙 a) : p ≫ q ≫ r ≫ s ⟶ s :=
  𝟙 _ ⊗≫ E.hom ▷ s ⊗≫ 𝟙 s

/-- The complete left-whiskered unit word retains the supplied loop Iso. -/
def leftUnitWord {a b c d : B} (s : a ⟶ b) (p : b ⟶ c) (q : c ⟶ d)
    (r : d ⟶ b) (E : p ≫ q ≫ r ≅ 𝟙 b) : s ≫ p ≫ q ≫ r ⟶ s :=
  𝟙 _ ⊗≫ s ◁ E.hom ⊗≫ 𝟙 s

/-- Complete receiver and input equality preserves the right loop word. -/
theorem rightUnitWord_heq_of_full_receiver
    {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
    (hCarrier : H = K) (hDictionary : HEq C D)
    {a b c d : H} {a' b' c' d' : K}
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ a} {s : a ⟶ d}
    {p' : a' ⟶ b'} {q' : b' ⟶ c'} {r' : c' ⟶ a'} {s' : a' ⟶ d'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') (hs : HEq s s')
    (I : p ≫ q ≫ r ≅ 𝟙 a) (J : p' ≫ q' ≫ r' ≅ 𝟙 a') (hI : HEq I J) :
    HEq (rightUnitWord p q r s I) (rightUnitWord p' q' r' s' J) := by
  cases hCarrier
  cases hDictionary
  cases ha
  cases hb
  cases hc
  cases hd
  cases hp
  cases hq
  cases hr
  cases hs
  cases hI
  rfl

/-- Complete receiver and input equality preserves the left loop word. -/
theorem leftUnitWord_heq_of_full_receiver
    {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
    (hCarrier : H = K) (hDictionary : HEq C D)
    {a b c d : H} {a' b' c' d' : K}
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    {s : a ⟶ b} {p : b ⟶ c} {q : c ⟶ d} {r : d ⟶ b}
    {s' : a' ⟶ b'} {p' : b' ⟶ c'} {q' : c' ⟶ d'} {r' : d' ⟶ b'}
    (hs : HEq s s') (hp : HEq p p') (hq : HEq q q') (hr : HEq r r')
    (I : p ≫ q ≫ r ≅ 𝟙 b) (J : p' ≫ q' ≫ r' ≅ 𝟙 b') (hI : HEq I J) :
    HEq (leftUnitWord s p q r I) (leftUnitWord s' p' q' r' J) := by
  cases hCarrier
  cases hDictionary
  cases ha
  cases hb
  cases hc
  cases hd
  cases hs
  cases hp
  cases hq
  cases hr
  cases hI
  rfl

/-- The whole right unit word agrees with its original grouped source and loop comparison. -/
theorem rightUnitWord_frame {a b c d : B} (p : a ⟶ b) (q : b ⟶ c)
    (r : c ⟶ a) (s : a ⟶ d) (E : p ≫ q ≫ r ≅ 𝟙 a) :
    (α_ p q r ≪≫ E).hom ▷ s ≫ (λ_ s).hom =
      (fourWordSourceFrame p q r s).inv ≫ rightUnitWord p q r s E := by
  simp only [fourWordSourceFrame, rightUnitWord, bicategoricalComp,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

/-- The whole left unit word agrees with its original grouped source and loop comparison. -/
theorem leftUnitWord_frame {a b c d : B} (s : a ⟶ b) (p : b ⟶ c)
    (q : c ⟶ d) (r : d ⟶ b) (E : p ≫ q ≫ r ≅ 𝟙 b) :
    (α_ s p q).hom ▷ r ≫ (α_ s (p ≫ q) r).hom ≫
      s ◁ (α_ p q r ≪≫ E).hom ≫ (ρ_ s).hom =
        (fourWordSourceFrame s p q r).inv ≫ leftUnitWord s p q r E := by
  simp only [fourWordSourceFrame, leftUnitWord, bicategoricalComp,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.rightUnitWord_frame
#print axioms CategoryTheory.Bicategory.leftUnitWord_frame
#print axioms CategoryTheory.Bicategory.rightUnitWord_heq_of_full_receiver
#print axioms CategoryTheory.Bicategory.leftUnitWord_heq_of_full_receiver
