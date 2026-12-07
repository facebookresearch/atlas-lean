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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Pseudofunctor
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Comparison

import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Whiskering for the cubical product construction

The equations use the given strict axis functors and the full original
naturality of the positive mixed interchanger.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

section Rectangle

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

private theorem leftWhiskering_rectangle {x₀ x₁ x₂ y₁ y₂ z₂ : D}
    {a : x₀ ⟶ x₁} {b c : x₁ ⟶ x₂} {d : x₂ ⟶ y₂}
    {e : x₁ ⟶ y₁} {t u : y₁ ⟶ y₂} {v w : y₂ ⟶ z₂}
    {ab ac : x₀ ⟶ x₂} {dv dw : x₂ ⟶ z₂}
    (hab : ab = a ≫ b) (hac : ac = a ≫ c)
    (hdv : dv = d ≫ v) (hdw : dw = d ≫ w)
    (β : b ⟶ c) (β' : t ⟶ u) (α : v ⟶ w)
    (γb : b ≫ d ≅ e ≫ t) (γc : c ≫ d ≅ e ≫ u)
    (hΓ : β ▷ d ≫ γc.hom = γb.hom ≫ e ◁ β') :
    ((eqToHom hab ≫ a ◁ β ≫ eqToHom hac.symm) ▷ dv) ≫
        (ac ◁ (eqToHom hdv ≫ d ◁ α ≫ eqToHom hdw.symm)) ≫
          (rectangleComparison a c d e u w ac dw hac hdw γc).hom =
      (rectangleComparison a b d e t v ab dv hab hdv γb).hom ≫
        (a ≫ e) ◁ (β' ▷ v ≫ u ◁ α) := by
  subst ab
  subst ac
  subst dv
  subst dw
  dsimp only [rectangleComparison]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id,
    Bicategory.whiskerLeft_comp, Category.assoc]
  bicat_rewrite using hΓ normalizing [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_normalize [Bicategory.whisker_exchange]

private theorem rightWhiskering_rectangle {x₀ x₁ x₂ y₁ y₂ z₂ : D}
    {a a' : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {d d' : x₂ ⟶ y₂}
    {e e' : x₁ ⟶ y₁} {t : y₁ ⟶ y₂} {v : y₂ ⟶ z₂}
    {ab ac : x₀ ⟶ x₂} {dv dw : x₂ ⟶ z₂}
    (hab : ab = a ≫ b) (hac : ac = a' ≫ b)
    (hdv : dv = d ≫ v) (hdw : dw = d' ≫ v)
    (α : a ⟶ a') (δ : d ⟶ d') (ε : e ⟶ e')
    (γ : b ≫ d ≅ e ≫ t) (γ' : b ≫ d' ≅ e' ≫ t)
    (hΓ : b ◁ δ ≫ γ'.hom = γ.hom ≫ ε ▷ t) :
    ((eqToHom hab ≫ α ▷ b ≫ eqToHom hac.symm) ▷ dv) ≫
        (ac ◁ (eqToHom hdv ≫ δ ▷ v ≫ eqToHom hdw.symm)) ≫
          (rectangleComparison a' b d' e' t v ac dw hac hdw γ').hom =
      (rectangleComparison a b d e t v ab dv hab hdv γ).hom ≫
        ((α ▷ e ≫ a' ◁ ε) ▷ (t ≫ v)) := by
  subst ab
  subst ac
  subst dv
  subst dw
  dsimp only [rectangleComparison]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id,
    Bicategory.comp_whiskerRight, Category.assoc]
  bicat_rewrite using hΓ normalizing [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whisker_exchange]
  bicat_normalize [Bicategory.whisker_exchange]

end Rectangle

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : CubicalData A B C obj)

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- Naturality of the complete composite comparison under left whiskering. -/
theorem productMapComp_whisker_left {p q r : A × B} (f : p ⟶ q)
    {g h : q ⟶ r} (η : g ⟶ h) (hF : IsCubical F) :
    F.productMap₂ (f ◁ η) ≫ (F.productMapComp f h).hom =
      (F.productMapComp f g).hom ≫ F.productMap f ◁ F.productMap₂ η := by
  have hΓ := hF.γ_naturality (𝟙 f.1) η.2
  simp only [StrictFunctor.map₂_id, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp] at hΓ
  have hRect := leftWhiskering_rectangle
    (StrictFunctor.map_comp (F.right p.1) f.2 g.2)
    (StrictFunctor.map_comp (F.right p.1) f.2 h.2)
    (StrictFunctor.map_comp (F.left r.2) f.1 g.1)
    (StrictFunctor.map_comp (F.left r.2) f.1 h.1)
    ((F.right p.1).map₂ η.2) ((F.right q.1).map₂ η.2)
    ((F.left r.2).map₂ η.1) (F.γ f.1 g.2) (F.γ f.1 h.2) hΓ
  simpa only [productMap, productMap₂, productMapComp, axisMapCompIso, rectangleComparison,
    Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.whiskerLeft_fst, Bicategory.Prod.whiskerLeft_snd,
    StrictFunctor.map₂_whiskerLeft, Category.assoc] using hRect

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The full left whiskering equation required by the product pseudofunctor. -/
theorem productMap₂_whisker_left {p q r : A × B} (f : p ⟶ q)
    {g h : q ⟶ r} (η : g ⟶ h) (hF : IsCubical F) :
    F.productMap₂ (f ◁ η) = (F.productMapComp f g).hom ≫
      F.productMap f ◁ F.productMap₂ η ≫ (F.productMapComp f h).inv := by
  apply (cancel_mono (F.productMapComp f h).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    F.productMapComp_whisker_left f η hF

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- Naturality of the complete composite comparison under right whiskering. -/
theorem productMapComp_whisker_right {p q r : A × B}
    {f g : p ⟶ q} (η : f ⟶ g) (h : q ⟶ r) (hF : IsCubical F) :
    F.productMap₂ (η ▷ h) ≫ (F.productMapComp g h).hom =
      (F.productMapComp f h).hom ≫ F.productMap₂ η ▷ F.productMap h := by
  have hΓ := hF.γ_naturality η.1 (𝟙 h.2)
  simp only [StrictFunctor.map₂_id, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at hΓ
  have hRect := rightWhiskering_rectangle
    (StrictFunctor.map_comp (F.right p.1) f.2 h.2)
    (StrictFunctor.map_comp (F.right p.1) g.2 h.2)
    (StrictFunctor.map_comp (F.left r.2) f.1 h.1)
    (StrictFunctor.map_comp (F.left r.2) g.1 h.1)
    ((F.right p.1).map₂ η.2) ((F.left r.2).map₂ η.1)
    ((F.left q.2).map₂ η.1) (F.γ f.1 h.2) (F.γ g.1 h.2) hΓ
  simpa only [productMap, productMap₂, productMapComp, axisMapCompIso, rectangleComparison,
    Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd,
    Bicategory.Prod.whiskerRight_fst, Bicategory.Prod.whiskerRight_snd,
    StrictFunctor.map₂_whiskerRight, Category.assoc] using hRect

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The full right whiskering equation required by the product pseudofunctor. -/
theorem productMap₂_whisker_right {p q r : A × B}
    {f g : p ⟶ q} (η : f ⟶ g) (h : q ⟶ r) (hF : IsCubical F) :
    F.productMap₂ (η ▷ h) = (F.productMapComp f h).hom ≫
      F.productMap₂ η ▷ F.productMap h ≫ (F.productMapComp g h).inv := by
  apply (cancel_mono (F.productMapComp g h).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    F.productMapComp_whisker_right η h hF

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The complete mixed two-cell pasting is preserved with the given cubical
  composite comparisons at both endpoints. -/
theorem productMap₂_horizontal {p q r : A × B} {f f' : p ⟶ q} {g g' : q ⟶ r}
    (α : f ⟶ f') (β : g ⟶ g') (hF : IsCubical F) :
    F.productMap₂ ((α ▷ g) ≫ (f' ◁ β)) =
      (F.productMapComp f g).hom ≫ F.productMap₂ α ▷ F.productMap g ≫
        F.productMap f' ◁ F.productMap₂ β ≫ (F.productMapComp f' g').inv := by
  rw [F.productMap₂_comp, F.productMap₂_whisker_right α g hF,
    F.productMap₂_whisker_left f' β hF]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Gray.CubicalData
