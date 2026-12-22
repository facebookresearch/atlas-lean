/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.PairWordFrame

/-!
# Ordinary clients of the receiver congruences and the pair word frames

Each structural frame is pinned at its exact endpoint map, so a regrouped or
reassociated word would no longer typecheck. The receiver transports are
restated with their explicit carrier, `Bicategory` instance and `Quiver.Hom`
binders, so the crossing of a word between two receivers keeps both instances
and all factor identifications rather than object components alone.
-/

noncomputable section

namespace CategoryTheory.Tests.BicategoryPairWordFrameImportIntegrity

open Category Bicategory

universe w v u uC vC wC

section Frames

variable {B : Type u} [Bicategory.{w, v} B]

example {a b c d e z : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ z) :
    p ≫ q ≫ r ≫ s ≫ t ≅ (p ≫ q) ≫ (r ≫ s) ≫ t :=
  pairWordFrame p q r s t

example {a b c d e z : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ z) :
    (p ≫ q) ≫ (r ≫ s) ≫ t ≅ (p ≫ q ≫ r) ≫ s ≫ t :=
  pairToTripleWordFrame p q r s t

example {a b c d e z : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ z) :
    (p ≫ q) ≫ r ≫ s ≫ t ≅ p ≫ (q ≫ r ≫ s) ≫ t :=
  pairToLastTripleWordFrame p q r s t

example {a b c d e : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) :
    p ≫ ((q ≫ r) ≫ s) ≅ (p ≫ q) ≫ r ≫ s :=
  leftTripleToPairWordFrame p q r s

example {a b c d e : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) :
    (p ≫ q) ≫ r ≫ s ≅ (p ≫ q ≫ r) ≫ s :=
  pairToFirstTripleWordFrame p q r s

example {a b c d : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    (p ≫ q) ≫ r ≅ p ≫ q ≫ r :=
  rightAssociatedWordFrame p q r

end Frames

section Receivers

example {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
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
      (@pairWordFrame B' bB' a' b' c' d' e' z' p' q' r' s' t') :=
  pairWordFrame_HEq_of_receiver_eq hB hStruct ha hb hc hd he hz hp hq hr hs ht

example {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c d : B} {a' b' c' d' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    {f : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {g : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {h : @Quiver.Hom B bB.toCategoryStruct.toQuiver c d}
    {f' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {g' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    {h' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver c' d'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') :
    HEq (@Bicategory.associator B bB a b c d f g h)
      (@Bicategory.associator B' bB' a' b' c' d' f' g' h') :=
  associatorIso_HEq_of_receiver_eq hB hStruct ha hb hc hd hf hg hh

end Receivers

section LocalCongruences

variable {C : Type uC} [Bicategory.{wC, vC} C]

example {x y x' y' : C} (hx : x = x') (hy : y = y')
    {p q r : x ⟶ y} {p' q' r' : x' ⟶ y'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r')
    {Γ : p ⟶ q} {Δ : q ⟶ r} {Γ' : p' ⟶ q'} {Δ' : q' ⟶ r'}
    (hΓ : HEq Γ Γ') (hΔ : HEq Δ Δ') : HEq (Γ ≫ Δ) (Γ' ≫ Δ') :=
  homThreeCompHEq hx hy hp hq hr hΓ hΔ

example {a b a' b' : C} (ha : a = a') (hb : b = b')
    {p : a ⟶ b} {p' : a' ⟶ b'} (hp : HEq p p') : HEq (𝟙 p) (𝟙 p') :=
  threeIdCongr ha hb hp

example {a b c d a' b' c' d' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : a' ⟶ b'} {q' : b' ⟶ c'} {r' : c' ⟶ d'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') :
    HEq (α_ p q r).hom (α_ p' q' r').hom :=
  assocHomCongr ha hb hc hd hp hq hr

end LocalCongruences

end CategoryTheory.Tests.BicategoryPairWordFrameImportIntegrity

#print axioms CategoryTheory.Bicategory.pairWordFrame_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.rightAssociatedWordFrame_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.associatorIso_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.homThreeCompHEq
#print axioms CategoryTheory.Bicategory.assocHomCongr
