/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-! Whole unit words with five supplied faces and every boundary coefficient retained. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The full right unit pasting contains all five face Isos and their literal coefficients. -/
def rightUnitPasting {a0 a1 a2 a3 a4 a5 a6 : B}
    (p : a0 ⟶ a1) (q : a1 ⟶ a2) (r : a2 ⟶ a0) (s : a0 ⟶ a6)
    (t : a2 ⟶ a3) (u : a3 ⟶ a6) (v : a3 ⟶ a4) (w : a4 ⟶ a6)
    (k : a1 ⟶ a5) (l : a5 ⟶ a4) (m : a6 ⟶ a5)
    (E1 : r ≫ s ≅ t ≫ u) (E2 : u ≅ v ≫ w)
    (E3 : q ≫ t ≫ v ≅ k ≫ l) (E4 : p ≫ k ≅ s ≫ m)
    (E5 : m ≫ l ≫ w ≅ 𝟙 a6) : p ≫ q ≫ r ≫ s ⟶ s :=
  𝟙 _ ⊗≫ (p ≫ q) ◁ E1.hom ⊗≫ (p ≫ q ≫ t) ◁ E2.hom ⊗≫
    p ◁ (E3.hom ▷ w) ⊗≫ E4.hom ▷ (l ≫ w) ⊗≫ s ◁ E5.hom ⊗≫ 𝟙 _

/-- The full left unit pasting contains all five face Isos and their literal coefficients. -/
def leftUnitPasting {a0 a1 a2 a3 a4 a5 a6 : B}
    (s : a0 ⟶ a1) (p : a1 ⟶ a2) (q : a2 ⟶ a3) (r : a3 ⟶ a1)
    (t : a0 ⟶ a4) (u : a4 ⟶ a2) (v : a0 ⟶ a5) (w : a5 ⟶ a4)
    (k : a5 ⟶ a6) (l : a6 ⟶ a3) (m : a6 ⟶ a0)
    (E1 : s ≫ p ≅ t ≫ u) (E2 : t ≅ v ≫ w)
    (E3 : w ≫ u ≫ q ≅ k ≫ l) (E4 : l ≫ r ≅ m ≫ s)
    (E5 : v ≫ k ≫ m ≅ 𝟙 a0) : s ≫ p ≫ q ≫ r ⟶ s :=
  𝟙 _ ⊗≫ E1.hom ▷ (q ≫ r) ⊗≫ E2.hom ▷ (u ≫ q ≫ r) ⊗≫
    v ◁ (E3.hom ▷ r) ⊗≫ (v ≫ k) ◁ E4.hom ⊗≫ E5.hom ▷ s ⊗≫ 𝟙 _

/-- Equal coefficients and all five whole face Isos preserve the entire right unit pasting. -/
theorem rightUnitPasting_HEq {a0 a1 a2 a3 a4 a5 a6 : B}
    {p p' : a0 ⟶ a1} {q q' : a1 ⟶ a2} {r r' : a2 ⟶ a0} {s s' : a0 ⟶ a6}
    {t t' : a2 ⟶ a3} {u u' : a3 ⟶ a6} {v v' : a3 ⟶ a4} {w w' : a4 ⟶ a6}
    {k k' : a1 ⟶ a5} {l l' : a5 ⟶ a4} {m m' : a6 ⟶ a5}
    (hp : p = p') (hq : q = q') (hr : r = r') (hs : s = s')
    (ht : t = t') (hu : u = u') (hv : v = v') (hw : w = w')
    (hk : k = k') (hl : l = l') (hm : m = m')
    {E1 : r ≫ s ≅ t ≫ u} {E1' : r' ≫ s' ≅ t' ≫ u'}
    {E2 : u ≅ v ≫ w} {E2' : u' ≅ v' ≫ w'}
    {E3 : q ≫ t ≫ v ≅ k ≫ l} {E3' : q' ≫ t' ≫ v' ≅ k' ≫ l'}
    {E4 : p ≫ k ≅ s ≫ m} {E4' : p' ≫ k' ≅ s' ≫ m'}
    {E5 : m ≫ l ≫ w ≅ 𝟙 a6} {E5' : m' ≫ l' ≫ w' ≅ 𝟙 a6}
    (h1 : HEq E1 E1') (h2 : HEq E2 E2') (h3 : HEq E3 E3')
    (h4 : HEq E4 E4') (h5 : HEq E5 E5') :
    HEq (rightUnitPasting p q r s t u v w k l m E1 E2 E3 E4 E5)
      (rightUnitPasting p' q' r' s' t' u' v' w' k' l' m' E1' E2' E3' E4' E5') := by
  cases hp
  cases hq
  cases hr
  cases hs
  cases ht
  cases hu
  cases hv
  cases hw
  cases hk
  cases hl
  cases hm
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  rfl

/-- Equal coefficients and all five whole face Isos preserve the entire left unit pasting. -/
theorem leftUnitPasting_HEq {a0 a1 a2 a3 a4 a5 a6 : B}
    {s s' : a0 ⟶ a1} {p p' : a1 ⟶ a2} {q q' : a2 ⟶ a3} {r r' : a3 ⟶ a1}
    {t t' : a0 ⟶ a4} {u u' : a4 ⟶ a2} {v v' : a0 ⟶ a5} {w w' : a5 ⟶ a4}
    {k k' : a5 ⟶ a6} {l l' : a6 ⟶ a3} {m m' : a6 ⟶ a0}
    (hs : s = s') (hp : p = p') (hq : q = q') (hr : r = r')
    (ht : t = t') (hu : u = u') (hv : v = v') (hw : w = w')
    (hk : k = k') (hl : l = l') (hm : m = m')
    {E1 : s ≫ p ≅ t ≫ u} {E1' : s' ≫ p' ≅ t' ≫ u'}
    {E2 : t ≅ v ≫ w} {E2' : t' ≅ v' ≫ w'}
    {E3 : w ≫ u ≫ q ≅ k ≫ l} {E3' : w' ≫ u' ≫ q' ≅ k' ≫ l'}
    {E4 : l ≫ r ≅ m ≫ s} {E4' : l' ≫ r' ≅ m' ≫ s'}
    {E5 : v ≫ k ≫ m ≅ 𝟙 a0} {E5' : v' ≫ k' ≫ m' ≅ 𝟙 a0}
    (h1 : HEq E1 E1') (h2 : HEq E2 E2') (h3 : HEq E3 E3')
    (h4 : HEq E4 E4') (h5 : HEq E5 E5') :
    HEq (leftUnitPasting s p q r t u v w k l m E1 E2 E3 E4 E5)
      (leftUnitPasting s' p' q' r' t' u' v' w' k' l' m' E1' E2' E3' E4' E5') := by
  cases hs
  cases hp
  cases hq
  cases hr
  cases ht
  cases hu
  cases hv
  cases hw
  cases hk
  cases hl
  cases hm
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  rfl

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.rightUnitPasting
#print axioms CategoryTheory.Bicategory.leftUnitPasting
#print axioms CategoryTheory.Bicategory.rightUnitPasting_HEq
#print axioms CategoryTheory.Bicategory.leftUnitPasting_HEq
