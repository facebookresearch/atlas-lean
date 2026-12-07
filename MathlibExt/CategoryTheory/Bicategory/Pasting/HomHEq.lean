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
# Stored homs of horizontal pasting across complete receivers

The existing two-square isomorphism comparison is projected to its stored
hom after identifying both complete receivers and every original boundary.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category Bicategory

universe w v u

/-- The stored hom of a two-square paste respects the complete receiver comparison. -/
theorem leftAdjointSquare_hcomp_heq_of_full_receiver
    {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
    (hCarrier : H = K) (hStructure : HEq C D)
    {a₀ a₁ a₂ b₀ b₁ b₂ : H} {a₀' a₁' a₂' b₀' b₁' b₂' : K}
    (ha₀ : HEq a₀ a₀') (ha₁ : HEq a₁ a₁') (ha₂ : HEq a₂ a₂')
    (hb₀ : HEq b₀ b₀') (hb₁ : HEq b₁ b₁') (hb₂ : HEq b₂ b₂')
    {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂}
    {u₀' : a₀' ⟶ b₀'} {u₁' : a₁' ⟶ b₁'} {u₂' : a₂' ⟶ b₂'}
    (hu₀ : HEq u₀ u₀') (hu₁ : HEq u₁ u₁') (hu₂ : HEq u₂ u₂')
    {p₁ : a₀ ⟶ a₁} {q₁ : b₀ ⟶ b₁} {p₂ : a₁ ⟶ a₂} {q₂ : b₁ ⟶ b₂}
    {p₁' : a₀' ⟶ a₁'} {q₁' : b₀' ⟶ b₁'} {p₂' : a₁' ⟶ a₂'} {q₂' : b₁' ⟶ b₂'}
    (hp₁ : HEq p₁ p₁') (hq₁ : HEq q₁ q₁') (hp₂ : HEq p₂ p₂') (hq₂ : HEq q₂ q₂')
    (α : u₀ ≫ q₁ ≅ p₁ ≫ u₁) (α' : u₀' ≫ q₁' ≅ p₁' ≫ u₁') (hα : HEq α α')
    (β : u₁ ≫ q₂ ≅ p₂ ≫ u₂) (β' : u₁' ≫ q₂' ≅ p₂' ≫ u₂') (hβ : HEq β β') :
    HEq (leftAdjointSquare.hcomp α.hom β.hom)
      (leftAdjointSquare.hcomp α'.hom β'.hom) := by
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
  have hPaste := hcompIso_heq_of_full_receiver
    (H := H) (K := H) (C := C) (D := C) rfl (HEq.refl C)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    α α' hα β β' hβ
  simpa only [hcompIso_hom] using
    heq_of_eq (congrArg Iso.hom (eq_of_heq hPaste))

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.leftAdjointSquare_hcomp_heq_of_full_receiver
