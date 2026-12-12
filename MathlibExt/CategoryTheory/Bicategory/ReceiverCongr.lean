/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import MathlibExt.CategoryTheory.Iso.CategoryTransport.Projections

/-! Whole bicategorical comparisons at separate complete bicategory receivers. -/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

/-- The full associator Iso is retained at equal carrier and bicategory receivers. -/
theorem associatorIso_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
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
      (@Bicategory.associator B' bB' a' b' c' d' f' g' h') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hd
  cases hf
  cases hg
  cases hh
  rfl

/-- Left whiskering retains the full carrier, bicategory and endpoint receivers. -/
theorem whiskerLeft_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c : B} {a' b' c' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c')
    {f : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {g h : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {f' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {g' h' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {eta : @Quiver.Hom (@Quiver.Hom B bB.toCategoryStruct.toQuiver b c)
      (bB.homCategory b c).toCategoryStruct.toQuiver g h}
    {eta' : @Quiver.Hom (@Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c')
      (bB'.homCategory b' c').toCategoryStruct.toQuiver g' h'}
    (hEta : HEq eta eta') :
    HEq (@Bicategory.whiskerLeft B bB a b c f g h eta)
      (@Bicategory.whiskerLeft B' bB' a' b' c' f' g' h' eta') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hf
  cases hg
  cases hh
  cases hEta
  rfl

/-- Right whiskering retains the same complete receiver information. -/
theorem whiskerRight_HEq_of_receiver_eq
    {B B' : Type u} {bB : Bicategory.{w, v} B} {bB' : Bicategory.{w, v} B'}
    {a b c : B} {a' b' c' : B'} (hB : B = B') (hStruct : HEq bB bB')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c')
    {f g : @Quiver.Hom B bB.toCategoryStruct.toQuiver a b}
    {h : @Quiver.Hom B bB.toCategoryStruct.toQuiver b c}
    {f' g' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b'}
    {h' : @Quiver.Hom B' bB'.toCategoryStruct.toQuiver b' c'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {eta : @Quiver.Hom (@Quiver.Hom B bB.toCategoryStruct.toQuiver a b)
      (bB.homCategory a b).toCategoryStruct.toQuiver f g}
    {eta' : @Quiver.Hom (@Quiver.Hom B' bB'.toCategoryStruct.toQuiver a' b')
      (bB'.homCategory a' b').toCategoryStruct.toQuiver f' g'}
    (hEta : HEq eta eta') :
    HEq (@Bicategory.whiskerRight B bB a b c f g eta h)
      (@Bicategory.whiskerRight B' bB' a' b' c' f' g' eta' h') := by
  cases hB
  cases hStruct
  cases ha
  cases hb
  cases hc
  cases hf
  cases hg
  cases hh
  cases hEta
  rfl

universe uC vC wC

open Category

/-- Ordinary three-cell composition is unchanged at identified local boundaries. -/
theorem homThreeCompHEq {C : Type uC} [Bicategory.{wC, vC} C]
    {x y x' y' : C} (hx : x = x') (hy : y = y')
    {p q r : x ⟶ y} {p' q' r' : x' ⟶ y'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r')
    {Γ : p ⟶ q} {Δ : q ⟶ r} {Γ' : p' ⟶ q'} {Δ' : q' ⟶ r'}
    (hΓ : HEq Γ Γ') (hΔ : HEq Δ Δ') : HEq (Γ ≫ Δ) (Γ' ≫ Δ') := by
  cases hx
  cases hy
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hr
  cases eq_of_heq hΓ
  cases eq_of_heq hΔ
  rfl

/-- Ordinary left three-cell whiskering retains its value after exact boundary identification. -/
theorem homThreeLeftHEq {C : Type uC} [Bicategory.{wC, vC} C]
    {x y z x' y' z' : C} (hx : x = x') (hy : y = y') (hz : z = z')
    {p : x ⟶ y} {q r : y ⟶ z} {p' : x' ⟶ y'} {q' r' : y' ⟶ z'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r')
    {Γ : q ⟶ r} {Γ' : q' ⟶ r'} (hΓ : HEq Γ Γ') : HEq (p ◁ Γ) (p' ◁ Γ') := by
  cases hx
  cases hy
  cases hz
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hr
  cases eq_of_heq hΓ
  rfl

/-- Ordinary right three-cell whiskering retains its value after exact boundary identification. -/
theorem homThreeRightHEq {C : Type uC} [Bicategory.{wC, vC} C]
    {x y z x' y' z' : C} (hx : x = x') (hy : y = y') (hz : z = z')
    {p q : x ⟶ y} {r : y ⟶ z} {p' q' : x' ⟶ y'} {r' : y' ⟶ z'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r')
    {Γ : p ⟶ q} {Γ' : p' ⟶ q'} (hΓ : HEq Γ Γ') : HEq (Γ ▷ r) (Γ' ▷ r') := by
  cases hx
  cases hy
  cases hz
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq hr
  cases eq_of_heq hΓ
  rfl

/-- Whole local isomorphism equality retains its hom at identified object and arrow boundaries. -/
theorem localIsoHomHEq {C : Type uC} [Bicategory.{wC, vC} C]
    {x y x' y' : C} (hx : x = x') (hy : y = y')
    {p q : x ⟶ y} {p' q' : x' ⟶ y'} (hp : HEq p p') (hq : HEq q q')
    {L : p ≅ q} {M : p' ≅ q'} (h : HEq L M) : HEq L.hom M.hom := by
  cases hx
  cases hy
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq h
  rfl

/-- The inverse direction is retained by the same entire local isomorphism. -/
theorem localIsoInvHEq {C : Type uC} [Bicategory.{wC, vC} C]
    {x y x' y' : C} (hx : x = x') (hy : y = y')
    {p q : x ⟶ y} {p' q' : x' ⟶ y'} (hp : HEq p p') (hq : HEq q q')
    {L : p ≅ q} {M : p' ≅ q'} (h : HEq L M) : HEq L.inv M.inv := by
  cases hx
  cases hy
  cases eq_of_heq hp
  cases eq_of_heq hq
  cases eq_of_heq h
  rfl

section LocalCongruence

variable {C : Type uC} [Bicategory.{wC, vC} C]

theorem threeIdCongr {a b a' b' : C}
    (ha : a = a') (hb : b = b') {p : a ⟶ b} {p' : a' ⟶ b'} (hp : HEq p p') :
    HEq (𝟙 p) (𝟙 p') := by
  cases ha
  cases hb
  cases eq_of_heq hp
  rfl

theorem assocHomCongr {a b c d a' b' c' d' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : a' ⟶ b'} {q' : b' ⟶ c'} {r' : c' ⟶ d'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') :
    HEq (α_ p q r).hom (α_ p' q' r').hom := by
  cases ha
  cases hb
  cases hc
  cases hd
  have hIso := associatorIso_HEq_of_receiver_eq
    (B := C) (B' := C) rfl (HEq.refl (inferInstance : Bicategory.{wC, vC} C))
    (ha := HEq.refl a) (hb := HEq.refl b) (hc := HEq.refl c) (hd := HEq.refl d)
    hp hq hr
  have hSource : HEq ((p ≫ q) ≫ r) ((p' ≫ q') ≫ r') := by
    cases eq_of_heq hp
    cases eq_of_heq hq
    cases eq_of_heq hr
    rfl
  have hTarget : HEq (p ≫ (q ≫ r)) (p' ≫ (q' ≫ r')) := by
    cases eq_of_heq hp
    cases eq_of_heq hq
    cases eq_of_heq hr
    rfl
  exact CategoryTheory.heq_iso_hom_categories rfl
    (HEq.refl (inferInstance : Category.{wC} (a ⟶ d))) hSource hTarget hIso

theorem assocInvCongr {a b c d a' b' c' d' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {p' : a' ⟶ b'} {q' : b' ⟶ c'} {r' : c' ⟶ d'}
    (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') :
    HEq (α_ p q r).inv (α_ p' q' r').inv := by
  cases ha
  cases hb
  cases hc
  cases hd
  have hIso := associatorIso_HEq_of_receiver_eq
    (B := C) (B' := C) rfl (HEq.refl (inferInstance : Bicategory.{wC, vC} C))
    (ha := HEq.refl a) (hb := HEq.refl b) (hc := HEq.refl c) (hd := HEq.refl d)
    hp hq hr
  have hSource : HEq ((p ≫ q) ≫ r) ((p' ≫ q') ≫ r') := by
    cases eq_of_heq hp
    cases eq_of_heq hq
    cases eq_of_heq hr
    rfl
  have hTarget : HEq (p ≫ (q ≫ r)) (p' ≫ (q' ≫ r')) := by
    cases eq_of_heq hp
    cases eq_of_heq hq
    cases eq_of_heq hr
    rfl
  exact CategoryTheory.heq_iso_inv_categories rfl
    (HEq.refl (inferInstance : Category.{wC} (a ⟶ d))) hSource hTarget hIso

theorem leftHomCongr {a b a' b' : C}
    (ha : a = a') (hb : b = b') {p : a ⟶ b} {p' : a' ⟶ b'} (hp : HEq p p') :
    HEq (λ_ p).hom (λ_ p').hom := by
  cases ha
  cases hb
  cases eq_of_heq hp
  rfl

theorem leftInvCongr {a b a' b' : C}
    (ha : a = a') (hb : b = b') {p : a ⟶ b} {p' : a' ⟶ b'} (hp : HEq p p') :
    HEq (λ_ p).inv (λ_ p').inv := by
  cases ha
  cases hb
  cases eq_of_heq hp
  rfl

theorem rightHomCongr {a b a' b' : C}
    (ha : a = a') (hb : b = b') {p : a ⟶ b} {p' : a' ⟶ b'} (hp : HEq p p') :
    HEq (ρ_ p).hom (ρ_ p').hom := by
  cases ha
  cases hb
  cases eq_of_heq hp
  rfl

theorem rightInvCongr {a b a' b' : C}
    (ha : a = a') (hb : b = b') {p : a ⟶ b} {p' : a' ⟶ b'} (hp : HEq p p') :
    HEq (ρ_ p).inv (ρ_ p').inv := by
  cases ha
  cases hb
  cases eq_of_heq hp
  rfl

/-- Whole local Iso transport follows from its actual forward cell image. -/
theorem isoCongrOfHom {a b a' b' : C}
    (ha : a = a') (hb : b = b') {p q : a ⟶ b} {p' q' : a' ⟶ b'}
    (hp : HEq p p') (hq : HEq q q') {M : p ≅ q} {N : p' ≅ q'}
    (hM : HEq M.hom N.hom) : HEq M N := by
  cases ha
  cases hb
  cases eq_of_heq hp
  cases eq_of_heq hq
  exact heq_of_eq (Iso.ext (eq_of_heq hM))

end LocalCongruence

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.associatorIso_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.whiskerLeft_HEq_of_receiver_eq
#print axioms CategoryTheory.Bicategory.whiskerRight_HEq_of_receiver_eq
