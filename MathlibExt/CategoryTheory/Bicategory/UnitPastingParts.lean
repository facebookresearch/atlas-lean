/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Bicategory.UnitPastingWord
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! Complete first two faces, middle Pi face and final two faces of the left unit pasting. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The entire first two-face block retains all boundary coefficients and both full Isos. -/
def leftUnitPrefix {a0 a1 a2 a3 a4 a5 : B}
    (s : a0 ⟶ a1) (p : a1 ⟶ a2) (q : a2 ⟶ a3) (r : a3 ⟶ a1)
    (t : a0 ⟶ a4) (u : a4 ⟶ a2) (v : a0 ⟶ a5) (w : a5 ⟶ a4)
    (E1 : s ≫ p ≅ t ≫ u) (E2 : t ≅ v ≫ w) :
    s ≫ p ≫ q ≫ r ⟶ v ≫ w ≫ u ≫ q ≫ r :=
  𝟙 _ ⊗≫ E1.hom ▷ (q ≫ r) ⊗≫ E2.hom ▷ (u ≫ q ≫ r) ⊗≫ 𝟙 _

/-- The entire middle Pi block retains its complete supplied Iso and both structural frames. -/
def leftUnitMiddle {a0 a1 a2 a3 a4 a5 a6 : B}
    (v : a0 ⟶ a5) (w : a5 ⟶ a4) (u : a4 ⟶ a2) (q : a2 ⟶ a3)
    (r : a3 ⟶ a1) (k : a5 ⟶ a6) (l : a6 ⟶ a3)
    (E3 : w ≫ u ≫ q ≅ k ≫ l) :
    v ≫ w ≫ u ≫ q ≫ r ⟶ v ≫ k ≫ l ≫ r :=
  𝟙 _ ⊗≫ v ◁ (E3.hom ▷ r) ⊗≫ 𝟙 _

/-- The entire final two-face block retains both complete Isos and the final unitor frame. -/
def leftUnitTail {a0 a1 a3 a5 a6 : B}
    (v : a0 ⟶ a5) (k : a5 ⟶ a6) (l : a6 ⟶ a3)
    (r : a3 ⟶ a1) (m : a6 ⟶ a0) (s : a0 ⟶ a1)
    (E4 : l ≫ r ≅ m ≫ s) (E5 : v ≫ k ≫ m ≅ 𝟙 a0) :
    v ≫ k ≫ l ≫ r ⟶ s :=
  𝟙 _ ⊗≫ (v ≫ k) ◁ E4.hom ⊗≫ E5.hom ▷ s ⊗≫ 𝟙 _

/-- The whole five-face unit word is the entire first block, Pi block and final block. -/
theorem leftUnitPasting_split {a0 a1 a2 a3 a4 a5 a6 : B}
    (s : a0 ⟶ a1) (p : a1 ⟶ a2) (q : a2 ⟶ a3) (r : a3 ⟶ a1)
    (t : a0 ⟶ a4) (u : a4 ⟶ a2) (v : a0 ⟶ a5) (w : a5 ⟶ a4)
    (k : a5 ⟶ a6) (l : a6 ⟶ a3) (m : a6 ⟶ a0)
    (E1 : s ≫ p ≅ t ≫ u) (E2 : t ≅ v ≫ w)
    (E3 : w ≫ u ≫ q ≅ k ≫ l) (E4 : l ≫ r ≅ m ≫ s)
    (E5 : v ≫ k ≫ m ≅ 𝟙 a0) :
    leftUnitPasting s p q r t u v w k l m E1 E2 E3 E4 E5 =
      leftUnitPrefix s p q r t u v w E1 E2 ≫
        leftUnitMiddle v w u q r k l E3 ≫ leftUnitTail v k l r m s E4 E5 := by
  simp only [leftUnitPasting, leftUnitPrefix, leftUnitMiddle, leftUnitTail,
    bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- All eight coefficients and both whole faces preserve the complete first block. -/
theorem leftUnitPrefix_HEq {a0 a1 a2 a3 a4 a5 : B}
    {s s' : a0 ⟶ a1} {p p' : a1 ⟶ a2} {q q' : a2 ⟶ a3} {r r' : a3 ⟶ a1}
    {t t' : a0 ⟶ a4} {u u' : a4 ⟶ a2} {v v' : a0 ⟶ a5} {w w' : a5 ⟶ a4}
    (hs : s = s') (hp : p = p') (hq : q = q') (hr : r = r')
    (ht : t = t') (hu : u = u') (hv : v = v') (hw : w = w')
    {E1 : s ≫ p ≅ t ≫ u} {E1' : s' ≫ p' ≅ t' ≫ u'}
    {E2 : t ≅ v ≫ w} {E2' : t' ≅ v' ≫ w'} (h1 : HEq E1 E1') (h2 : HEq E2 E2') :
    HEq (leftUnitPrefix s p q r t u v w E1 E2)
      (leftUnitPrefix s' p' q' r' t' u' v' w' E1' E2') := by
  cases hs
  cases hp
  cases hq
  cases hr
  cases ht
  cases hu
  cases hv
  cases hw
  cases h1
  cases h2
  rfl

/-- All seven coefficients and the whole Pi Iso preserve the complete middle block. -/
theorem leftUnitMiddle_HEq {a0 a1 a2 a3 a4 a5 a6 : B}
    {v v' : a0 ⟶ a5} {w w' : a5 ⟶ a4} {u u' : a4 ⟶ a2} {q q' : a2 ⟶ a3}
    {r r' : a3 ⟶ a1} {k k' : a5 ⟶ a6} {l l' : a6 ⟶ a3}
    (hv : v = v') (hw : w = w') (hu : u = u') (hq : q = q')
    (hr : r = r') (hk : k = k') (hl : l = l')
    {E3 : w ≫ u ≫ q ≅ k ≫ l} {E3' : w' ≫ u' ≫ q' ≅ k' ≫ l'} (h3 : HEq E3 E3') :
    HEq (leftUnitMiddle v w u q r k l E3) (leftUnitMiddle v' w' u' q' r' k' l' E3') := by
  cases hv
  cases hw
  cases hu
  cases hq
  cases hr
  cases hk
  cases hl
  cases h3
  rfl

/-- All six coefficients and both full final faces preserve the complete tail block. -/
theorem leftUnitTail_HEq {a0 a1 a3 a5 a6 : B}
    {v v' : a0 ⟶ a5} {k k' : a5 ⟶ a6} {l l' : a6 ⟶ a3}
    {r r' : a3 ⟶ a1} {m m' : a6 ⟶ a0} {s s' : a0 ⟶ a1}
    (hv : v = v') (hk : k = k') (hl : l = l')
    (hr : r = r') (hm : m = m') (hs : s = s')
    {E4 : l ≫ r ≅ m ≫ s} {E4' : l' ≫ r' ≅ m' ≫ s'}
    {E5 : v ≫ k ≫ m ≅ 𝟙 a0} {E5' : v' ≫ k' ≫ m' ≅ 𝟙 a0}
    (h4 : HEq E4 E4') (h5 : HEq E5 E5') :
    HEq (leftUnitTail v k l r m s E4 E5) (leftUnitTail v' k' l' r' m' s' E4' E5') := by
  cases hv
  cases hk
  cases hl
  cases hr
  cases hm
  cases hs
  cases h4
  cases h5
  rfl

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.leftUnitPasting_split
#print axioms CategoryTheory.Bicategory.leftUnitPrefix_HEq
#print axioms CategoryTheory.Bicategory.leftUnitMiddle_HEq
#print axioms CategoryTheory.Bicategory.leftUnitTail_HEq
