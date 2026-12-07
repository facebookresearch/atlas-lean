/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Iso

/-! # Pasting of isomorphism squares and equality caps -/

@[expose] public section

namespace CategoryTheory.Iso.CappedSquares

universe uM vM

/-- Both routes around a pentagon of equality isomorphisms agree. -/
theorem cap_pentagon {M : Type uM} [Category.{vM} M] {x₀ x₁ x₂ x₃ x₄ : M}
    (h₀₁ : x₀ = x₁) (h₁₂ : x₁ = x₂) (h₂₃ : x₂ = x₃) (h₀₄ : x₀ = x₄) (h₄₃ : x₄ = x₃) :
    eqToIso h₀₁ ≪≫ (eqToIso h₁₂ ≪≫ eqToIso h₂₃) = eqToIso h₀₄ ≪≫ eqToIso h₄₃ := by
  cases h₀₁
  cases h₁₂
  cases h₂₃
  cases h₀₄
  change eqToIso (rfl : x₀ = x₀) ≪≫ (eqToIso rfl ≪≫ eqToIso rfl) = eqToIso rfl ≪≫ eqToIso rfl
  simp only [eqToIso_refl, Iso.refl_trans]

/-- Paste two consecutive commuting squares of isomorphisms. -/
theorem paste_step_squares {M : Type uM} [Category.{vM} M] {x₀ x₁ x₂ y₀ y₁ y₂ : M}
    {i : x₀ ≅ y₀} {j : x₁ ≅ y₁} {k : x₂ ≅ y₂}
    {s : x₀ ≅ x₁} {s' : x₁ ≅ x₂} {t : y₀ ≅ y₁} {t' : y₁ ≅ y₂}
    (h : i ≪≫ t = s ≪≫ j) (h' : j ≪≫ t' = s' ≪≫ k) :
    i ≪≫ (t ≪≫ t') = (s ≪≫ s') ≪≫ k := calc
  _ = (i ≪≫ t) ≪≫ t' := (Iso.trans_assoc i t t').symm
  _ = (s ≪≫ j) ≪≫ t' := congrArg (fun w => w ≪≫ t') h
  _ = s ≪≫ (j ≪≫ t') := Iso.trans_assoc s j t'
  _ = s ≪≫ (s' ≪≫ k) := congrArg (fun w => s ≪≫ w) h'
  _ = _ := (Iso.trans_assoc s s' k).symm

/-- Recover the other vertical isomorphism from the commuting square. -/
theorem move_caps {M : Type uM} [Category.{vM} M] {x x' y y' : M}
    {i : x ≅ y} {j : x' ≅ y'} {s : x ≅ x'} {t : y ≅ y'} (h : i ≪≫ t = s ≪≫ j) :
    s.symm ≪≫ (i ≪≫ t) = j := by
  rw [h, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]

/-- Invert the horizontal comparison isomorphisms in a commuting square. -/
theorem reverse_square {M : Type uM} [Category.{vM} M] {x x' y y' : M}
    {i : x ≅ y} {j : x' ≅ y'} {s : x ≅ x'} {t : y ≅ y'} (h : i ≪≫ t = s ≪≫ j) :
    i.symm ≪≫ s = t ≪≫ j.symm := by
  have shifted : i.symm ≪≫ s ≪≫ j = t := move_caps h.symm
  calc
    i.symm ≪≫ s = (i.symm ≪≫ s ≪≫ j) ≪≫ j.symm := by
      simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    _ = t ≪≫ j.symm := congrArg (fun k => k ≪≫ j.symm) shifted

/-- Replace the given prefix by its two factors and re-associate. -/
theorem rebracket {M : Type uM} [Category.{vM} M] {w x y z : M}
    (i : w ≅ x) (j : x ≅ y) (k : y ≅ z) (l : w ≅ y) (h : l = i ≪≫ j) :
    l ≪≫ k = i ≪≫ (j ≪≫ k) :=
  (congrArg (fun m => m ≪≫ k) h).trans (Iso.trans_assoc i j k)

end CategoryTheory.Iso.CappedSquares
