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

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp

/-!
# Horizontal pasting across equal bicategory receivers

Identify the complete carrier and bicategory structure before transporting
the objects, arrows, and stored squares of a two-face pasting. This keeps
each square on its own original receiver during elaboration.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

/-- Horizontal pasting preserves heterogeneous equality of its entire receiver
  and both stored squares, including every object and arrow boundary. -/
theorem hcompIso_heq_of_full_receiver
    {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
    (hCarrier : H = K) (hStructure : HEq C D)
    {a₀ a₁ a₂ b₀ b₁ b₂ : H} {a₀' a₁' a₂' b₀' b₁' b₂' : K}
    (ha₀ : HEq a₀ a₀') (ha₁ : HEq a₁ a₁') (ha₂ : HEq a₂ a₂')
    (hb₀ : HEq b₀ b₀') (hb₁ : HEq b₁ b₁') (hb₂ : HEq b₂ b₂')
    {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂}
    {u₀' : a₀' ⟶ b₀'} {u₁' : a₁' ⟶ b₁'} {u₂' : a₂' ⟶ b₂'}
    (hu₀ : HEq u₀ u₀') (hu₁ : HEq u₁ u₁') (hu₂ : HEq u₂ u₂')
    {p₁ : a₀ ⟶ a₁} {q₁ : b₀ ⟶ b₁}
    {p₂ : a₁ ⟶ a₂} {q₂ : b₁ ⟶ b₂}
    {p₁' : a₀' ⟶ a₁'} {q₁' : b₀' ⟶ b₁'}
    {p₂' : a₁' ⟶ a₂'} {q₂' : b₁' ⟶ b₂'}
    (hp₁ : HEq p₁ p₁') (hq₁ : HEq q₁ q₁')
    (hp₂ : HEq p₂ p₂') (hq₂ : HEq q₂ q₂')
    (α : u₀ ≫ q₁ ≅ p₁ ≫ u₁) (α' : u₀' ≫ q₁' ≅ p₁' ≫ u₁')
    (hα : HEq α α')
    (β : u₁ ≫ q₂ ≅ p₂ ≫ u₂) (β' : u₁' ≫ q₂' ≅ p₂' ≫ u₂')
    (hβ : HEq β β') :
    HEq (hcompIso β α) (hcompIso β' α') := by
  cases hCarrier
  cases hStructure
  cases ha₀
  cases ha₁
  cases ha₂
  cases hb₀
  cases hb₁
  cases hb₂
  cases hu₀
  cases hu₁
  cases hu₂
  cases hp₁
  cases hq₁
  cases hp₂
  cases hq₂
  cases hα
  cases hβ
  rfl

end CategoryTheory.Bicategory
