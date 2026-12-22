/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.ReceiverCongr

/-! A whole structural frame grouping the first two and middle two factors of a word. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

/-- The full structural frame groups the first and middle pairs of a five-factor word. -/
def pairWordFrame {B : Type u} [Bicategory.{w, v} B] {a b c d e z : B}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ z) :
    p ≫ q ≫ r ≫ s ≫ t ≅ (p ≫ q) ≫ (r ≫ s) ≫ t :=
  whiskerLeftIso p
      (whiskerLeftIso q (whiskerRightIso (Iso.refl r) (s ≫ t) ≪≫ (α_ r s t).symm)) ≪≫
    (α_ p q ((r ≫ s) ≫ t)).symm

/-- Equal complete bicategory receivers and all word factors preserve the entire frame. -/
theorem pairWordFrame_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d e z : B} {a' b' c' d' e' z' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    (he : HEq e e') (hz : HEq z z')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver d e}
    {t : @Quiver.Hom B bB.toCategoryStruct.toQuiver e z}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver d' e'}
    {t' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver e' z'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') (hs : HEq s s') (ht : HEq t t') :
    HEq (@pairWordFrame B bB a b c d e z p q r s t)
      (@pairWordFrame B' bB' a' b' c' d' e' z' p' q' r' s' t') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hz
  cases hp
  cases hq
  cases hr
  cases hs
  cases ht
  rfl

/-- The full structural frame moves from two adjacent pairs to the first triple. -/
def pairToTripleWordFrame {B : Type u} [Bicategory.{w, v} B] {a b c d e z : B}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ z) :
    (p ≫ q) ≫ (r ≫ s) ≫ t ≅ (p ≫ q ≫ r) ≫ s ≫ t :=
  (α_ p q ((r ≫ s) ≫ t)) ≪≫
    whiskerLeftIso p
      (whiskerLeftIso q ((α_ r s t) ≪≫ whiskerRightIso (Iso.refl r) (s ≫ t)) ≪≫
        (α_ q r (s ≫ t)).symm) ≪≫
    (α_ p (q ≫ r) (s ≫ t)).symm

/-- Equal complete receivers and factors preserve the entire pair-to-triple frame. -/
theorem pairToTripleWordFrame_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d e z : B} {a' b' c' d' e' z' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    (he : HEq e e') (hz : HEq z z')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver d e}
    {t : @Quiver.Hom B bB.toCategoryStruct.toQuiver e z}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver d' e'}
    {t' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver e' z'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') (hs : HEq s s') (ht : HEq t t') :
    HEq (@pairToTripleWordFrame B bB a b c d e z p q r s t)
      (@pairToTripleWordFrame B' bB' a' b' c' d' e' z' p' q' r' s' t') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hz
  cases hp
  cases hq
  cases hr
  cases hs
  cases ht
  rfl

/-- The whole frame groups the final triple after the first adjacent pair. -/
def pairToLastTripleWordFrame {B : Type u} [Bicategory.{w, v} B] {a b c d e z : B}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ z) :
    (p ≫ q) ≫ r ≫ s ≫ t ≅ p ≫ (q ≫ r ≫ s) ≫ t :=
  (α_ p q (r ≫ s ≫ t)) ≪≫
    whiskerLeftIso p
      (whiskerLeftIso q (whiskerRightIso (Iso.refl r) (s ≫ t) ≪≫ (α_ r s t).symm) ≪≫
        (α_ q (r ≫ s) t).symm)

/-- Equal complete receivers and factors preserve the entire structural frame. -/
theorem pairToLastTripleWordFrame_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d e z : B} {a' b' c' d' e' z' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d') (he : HEq e e') (hz : HEq z z')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver d e}
    {t : @Quiver.Hom B bB.toCategoryStruct.toQuiver e z}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver d' e'}
    {t' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver e' z'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') (hs : HEq s s') (ht : HEq t t') :
    HEq (@pairToLastTripleWordFrame B bB a b c d e z p q r s t)
      (@pairToLastTripleWordFrame B' bB' a' b' c' d' e' z' p' q' r' s' t') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hz
  cases hp
  cases hq
  cases hr
  cases hs
  cases ht
  rfl

/-- The whole frame replaces a left-whiskered adjacent triple with the first pair. -/
def leftTripleToPairWordFrame {B : Type u} [Bicategory.{w, v} B] {a b c d e : B}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) :
    p ≫ ((q ≫ r) ≫ s) ≅ (p ≫ q) ≫ r ≫ s :=
  whiskerLeftIso p ((α_ q r s) ≪≫ whiskerRightIso (Iso.refl q) (r ≫ s)) ≪≫
    (α_ p q (r ≫ s)).symm

/-- Equal complete receivers and factors preserve the entire structural frame. -/
theorem leftTripleToPairWordFrame_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d e : B} {a' b' c' d' e' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d') (he : HEq e e')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver d e}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver d' e'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') (hs : HEq s s') :
    HEq (@leftTripleToPairWordFrame B bB a b c d e p q r s)
      (@leftTripleToPairWordFrame B' bB' a' b' c' d' e' p' q' r' s') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hp
  cases hq
  cases hr
  cases hs
  rfl

/-- The whole frame groups the first triple of a four-factor word. -/
def pairToFirstTripleWordFrame {B : Type u} [Bicategory.{w, v} B] {a b c d e : B}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) :
    (p ≫ q) ≫ r ≫ s ≅ (p ≫ q ≫ r) ≫ s :=
  (α_ p q (r ≫ s)) ≪≫
    whiskerLeftIso p (whiskerRightIso (Iso.refl q) (r ≫ s) ≪≫ (α_ q r s).symm) ≪≫
    (α_ p (q ≫ r) s).symm

/-- Equal complete receivers and factors preserve the entire structural frame. -/
theorem pairToFirstTripleWordFrame_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d e : B} {a' b' c' d' e' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d') (he : HEq e e')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {s : @Quiver.Hom B bB.toCategoryStruct.toQuiver d e}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    {s' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver d' e'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') (hs : HEq s s') :
    HEq (@pairToFirstTripleWordFrame B bB a b c d e p q r s)
      (@pairToFirstTripleWordFrame B' bB' a' b' c' d' e' p' q' r' s') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases hp
  cases hq
  cases hr
  cases hs
  rfl

/-- The whole frame right-associates three factors with its identity action. -/
def rightAssociatedWordFrame {B : Type u} [Bicategory.{w, v} B] {a b c d : B}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    (p ≫ q) ≫ r ≅ p ≫ q ≫ r :=
  (α_ p q r) ≪≫ whiskerRightIso (Iso.refl p) (q ≫ r)

/-- Equal complete receivers and factors preserve the entire structural frame. -/
theorem rightAssociatedWordFrame_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d : B} {a' b' c' d' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    {p : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {q : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {r : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {p' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {q' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {r' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') :
    HEq (@rightAssociatedWordFrame B bB a b c d p q r)
      (@rightAssociatedWordFrame B' bB' a' b' c' d' p' q' r') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases hp
  cases hq
  cases hr
  rfl

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.pairWordFrame_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.pairToTripleWordFrame_HEq_of_receiver_eq

#print axioms CategoryTheory.Bicategory.pairToLastTripleWordFrame_HEq_of_receiver_eq

#print axioms CategoryTheory.Bicategory.leftTripleToPairWordFrame_HEq_of_receiver_eq

#print axioms CategoryTheory.Bicategory.pairToFirstTripleWordFrame_HEq_of_receiver_eq

#print axioms CategoryTheory.Bicategory.rightAssociatedWordFrame_HEq_of_receiver_eq
