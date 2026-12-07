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

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-! Whole vertical-edge congruences for the two tensor-square slots. -/

@[expose] public section

namespace CategoryTheory

open Category Bicategory Pseudofunctor

universe x w v u

namespace TricategoryStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

/-- Changing the two vertical sides of a second-slot square commutes with tensoring. -/
theorem squareTensorLeft_vertical_congr {x₀ x₁ : a ⟶ b} (z : x₀ ⟶ x₁)
    {m₀ m₁ m₂ m₃ : b ⟶ c}
    {p p₁ : m₀ ⟶ m₁} {q : m₁ ⟶ m₃}
    {r : m₀ ⟶ m₂} {s s₁ : m₂ ⟶ m₃}
    (N : p ≫ q ≅ r ≫ s) (M : p₁ ≫ q ≅ r ≫ s₁)
    (k : p ≅ p₁) (l : s ≅ s₁)
    (h : (k.hom ▷ q) ≫ M.hom = N.hom ≫ (r ◁ l.hom)) :
    (comp'.map₂Iso ((Iso.refl z).prod k)).hom ▷ (x₁ ◁ₜ q) ≫
        (squareTensorLeft z M).hom =
      (squareTensorLeft z N).hom ≫
        (x₀ ◁ₜ r) ◁ (comp'.map₂Iso ((Iso.refl z).prod l)).hom := by
  let H := (a ⟶ b) × (b ⟶ c)
  let instH : Bicategory.{x, w} H :=
    @Bicategory.prod (a ⟶ b) (homBicategory a b) (b ⟶ c) (homBicategory b c)
  let : Bicategory.{x, w} H := instH
  let : Category.{x} (@Quiver.Hom H instH.toCategoryStruct.toQuiver
      (x₀, m₀) (x₁, m₃)) := instH.homCategory (x₀, m₀) (x₁, m₃)
  let C := comp' (a := a) (b := b) (c := c)
  let A₁ : @Quiver.Hom H instH.toCategoryStruct.toQuiver
      (x₁, m₁) (x₁, m₃) := Prod.mkHom (𝟙 x₁) q
  let A₀ : @Quiver.Hom H instH.toCategoryStruct.toQuiver
      (x₀, m₀) (x₀, m₂) := Prod.mkHom (𝟙 x₀) r
  let N₀ := (ρ_ z ≪≫ (λ_ z).symm).prod N
  let M₀ := (ρ_ z ≪≫ (λ_ z).symm).prod M
  let k₀ := (Iso.refl z).prod k
  let l₀ := (Iso.refl z).prod l
  have hp : N₀.hom ≫
      (@Bicategory.twoFactorComparisonIso H instH
        (x₀, m₀) (x₀, m₂) (x₁, m₃)
        A₀ A₀ (Prod.mkHom z s) (Prod.mkHom z s₁) (Iso.refl A₀) l₀).hom =
      (@Bicategory.twoFactorComparisonIso H instH
        (x₀, m₀) (x₁, m₁) (x₁, m₃)
        (Prod.mkHom z p) (Prod.mkHom z p₁) A₁ A₁ k₀ (Iso.refl A₁)).hom ≫ M₀.hom := by
    apply Prod.hom_ext
    · change
        ((ρ_ z).hom ≫ (λ_ z).inv) ≫
            ((𝟙 (𝟙 x₀) ▷ z) ≫ (𝟙 x₀ ◁ 𝟙 z)) =
          ((𝟙 z ▷ 𝟙 x₁) ≫ (z ◁ 𝟙 (𝟙 x₁))) ≫
            ((ρ_ z).hom ≫ (λ_ z).inv)
      simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
    · change N.hom ≫ ((𝟙 r ▷ s) ≫ (r ◁ l.hom)) =
        ((k.hom ▷ q) ≫ (p₁ ◁ 𝟙 q)) ≫ M.hom
      simpa only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id] using h.symm
  have hm := C.mapSquare_fourCorner_congr N₀ M₀
    k₀ (Iso.refl A₁) (Iso.refl A₀) l₀ hp
  simpa only [C, N₀, M₀, k₀, l₀, A₀, A₁,
    Pseudofunctor.mapSquare, squareTensorLeft, twoFactorComparisonIso,
    Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id] using hm.symm

/-- Changing the two vertical sides of a first-slot square commutes with tensoring. -/
theorem squareTensorRight_vertical_congr
    {m₀ m₁ m₂ m₃ : a ⟶ b}
    {p p₁ : m₀ ⟶ m₁} {q : m₁ ⟶ m₃}
    {r : m₀ ⟶ m₂} {s s₁ : m₂ ⟶ m₃}
    (N : p ≫ q ≅ r ≫ s) (M : p₁ ≫ q ≅ r ≫ s₁)
    (k : p ≅ p₁) (l : s ≅ s₁)
    (h : (k.hom ▷ q) ≫ M.hom = N.hom ≫ (r ◁ l.hom))
    {x₀ x₁ : b ⟶ c} (z : x₀ ⟶ x₁) :
    (comp'.map₂Iso (k.prod (Iso.refl z))).hom ▷ (q ▷ₜ x₁) ≫
        (squareTensorRight M z).hom =
      (squareTensorRight N z).hom ≫
        (r ▷ₜ x₀) ◁ (comp'.map₂Iso (l.prod (Iso.refl z))).hom := by
  let H := (a ⟶ b) × (b ⟶ c)
  let instH : Bicategory.{x, w} H :=
    @Bicategory.prod (a ⟶ b) (homBicategory a b) (b ⟶ c) (homBicategory b c)
  let : Bicategory.{x, w} H := instH
  let : Category.{x} (@Quiver.Hom H instH.toCategoryStruct.toQuiver
      (m₀, x₀) (m₃, x₁)) := instH.homCategory (m₀, x₀) (m₃, x₁)
  let C := comp' (a := a) (b := b) (c := c)
  let A₁ : @Quiver.Hom H instH.toCategoryStruct.toQuiver
      (m₁, x₁) (m₃, x₁) := Prod.mkHom q (𝟙 x₁)
  let A₀ : @Quiver.Hom H instH.toCategoryStruct.toQuiver
      (m₀, x₀) (m₂, x₀) := Prod.mkHom r (𝟙 x₀)
  let N₀ := N.prod (ρ_ z ≪≫ (λ_ z).symm)
  let M₀ := M.prod (ρ_ z ≪≫ (λ_ z).symm)
  let k₀ := k.prod (Iso.refl z)
  let l₀ := l.prod (Iso.refl z)
  have hp : N₀.hom ≫
      (@Bicategory.twoFactorComparisonIso H instH
        (m₀, x₀) (m₂, x₀) (m₃, x₁)
        A₀ A₀ (Prod.mkHom s z) (Prod.mkHom s₁ z) (Iso.refl A₀) l₀).hom =
      (@Bicategory.twoFactorComparisonIso H instH
        (m₀, x₀) (m₁, x₁) (m₃, x₁)
        (Prod.mkHom p z) (Prod.mkHom p₁ z) A₁ A₁ k₀ (Iso.refl A₁)).hom ≫ M₀.hom := by
    apply Prod.hom_ext
    · change N.hom ≫ ((𝟙 r ▷ s) ≫ (r ◁ l.hom)) =
        ((k.hom ▷ q) ≫ (p₁ ◁ 𝟙 q)) ≫ M.hom
      simpa only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id] using h.symm
    · change
        ((ρ_ z).hom ≫ (λ_ z).inv) ≫
            ((𝟙 (𝟙 x₀) ▷ z) ≫ (𝟙 x₀ ◁ 𝟙 z)) =
          ((𝟙 z ▷ 𝟙 x₁) ≫ (z ◁ 𝟙 (𝟙 x₁))) ≫
            ((ρ_ z).hom ≫ (λ_ z).inv)
      simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
  have hm := C.mapSquare_fourCorner_congr N₀ M₀
    k₀ (Iso.refl A₁) (Iso.refl A₀) l₀ hp
  simpa only [C, N₀, M₀, k₀, l₀, A₀, A₁,
    Pseudofunctor.mapSquare, squareTensorRight, twoFactorComparisonIso,
    Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id] using hm.symm

end TricategoryStruct

end CategoryTheory
