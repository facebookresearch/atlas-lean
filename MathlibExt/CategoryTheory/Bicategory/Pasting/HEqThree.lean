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

public import MathlibExt.CategoryTheory.Bicategory.Pasting.HEq

/-!
# Three-face pasting across equal bicategory receivers

Match the complete two receivers and each original square before constructing
the nested paste. This avoids specializing an intermediate two-face paste
while its point and category dictionaries are still unresolved.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

/-- A complete right-nested three-face paste preserves heterogeneous equality
  of its two receivers, all boundary points, and all three original squares. -/
theorem hcompIso_three_heq_of_full_receiver
    {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
    (hCarrier : H = K) (hStructure : HEq C D)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : H}
    {a₀' a₁' a₂' a₃' b₀' b₁' b₂' b₃' : K}
    (ha₀ : HEq a₀ a₀') (ha₁ : HEq a₁ a₁')
    (ha₂ : HEq a₂ a₂') (ha₃ : HEq a₃ a₃')
    (hb₀ : HEq b₀ b₀') (hb₁ : HEq b₁ b₁')
    (hb₂ : HEq b₂ b₂') (hb₃ : HEq b₃ b₃')
    {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃}
    {u₀' : a₀' ⟶ b₀'} {u₁' : a₁' ⟶ b₁'} {u₂' : a₂' ⟶ b₂'} {u₃' : a₃' ⟶ b₃'}
    (hu₀ : HEq u₀ u₀') (hu₁ : HEq u₁ u₁')
    (hu₂ : HEq u₂ u₂') (hu₃ : HEq u₃ u₃')
    {p₁ : a₀ ⟶ a₁} {p₂ : a₁ ⟶ a₂} {p₃ : a₂ ⟶ a₃}
    {q₁ : b₀ ⟶ b₁} {q₂ : b₁ ⟶ b₂} {q₃ : b₂ ⟶ b₃}
    {p₁' : a₀' ⟶ a₁'} {p₂' : a₁' ⟶ a₂'} {p₃' : a₂' ⟶ a₃'}
    {q₁' : b₀' ⟶ b₁'} {q₂' : b₁' ⟶ b₂'} {q₃' : b₂' ⟶ b₃'}
    (hp₁ : HEq p₁ p₁') (hp₂ : HEq p₂ p₂') (hp₃ : HEq p₃ p₃')
    (hq₁ : HEq q₁ q₁') (hq₂ : HEq q₂ q₂') (hq₃ : HEq q₃ q₃')
    (α : u₀ ≫ q₁ ≅ p₁ ≫ u₁) (α' : u₀' ≫ q₁' ≅ p₁' ≫ u₁') (hα : HEq α α')
    (β : u₁ ≫ q₂ ≅ p₂ ≫ u₂) (β' : u₁' ≫ q₂' ≅ p₂' ≫ u₂') (hβ : HEq β β')
    (γ : u₂ ≫ q₃ ≅ p₃ ≫ u₃) (γ' : u₂' ≫ q₃' ≅ p₃' ≫ u₃') (hγ : HEq γ γ') :
    HEq (hcompIso (hcompIso γ β) α) (hcompIso (hcompIso γ' β') α') := by
  cases hCarrier
  cases hStructure
  cases ha₀
  cases ha₁
  cases ha₂
  cases ha₃
  cases hb₀
  cases hb₁
  cases hb₂
  cases hb₃
  cases hu₀
  cases hu₁
  cases hu₂
  cases hu₃
  cases hp₁
  cases hp₂
  cases hp₃
  cases hq₁
  cases hq₂
  cases hq₃
  cases hα
  cases hβ
  cases hγ
  rfl

end CategoryTheory.Bicategory
