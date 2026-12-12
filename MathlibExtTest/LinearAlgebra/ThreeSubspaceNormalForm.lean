/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ThreeSubspaceNormalForm
import Mathlib.Algebra.Field.ZMod

open ThreeSubspaces Module

namespace TripleNormalFormTest

private abbrev K := ZMod 2
private abbrev leftAxis : Submodule K (K × K) := (⊤ : Submodule K K).prod ⊥
private abbrev rightAxis : Submodule K (K × K) := (⊥ : Submodule K K).prod ⊤
private def thirdLine : Submodule K (K × K) where
  carrier := {v | v.1 = v.2}
  zero_mem' := rfl
  add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
  smul_mem' := fun t _ hx => congrArg (t • ·) hx

-- The three different lines over the two-element field cannot share a coordinate-line basis.
example : ∀ p, HasNormalForm leftAxis rightAxis thirdLine p ↔ p = 1 := by
  have hsum : rightAxis ⊔ thirdLine = ⊤ := by
    apply top_unique
    rintro ⟨a, b⟩ _
    exact Submodule.mem_sup.mpr ⟨(0, b - a), ⟨by simp, by simp⟩, (a, a), rfl,
      Prod.ext (zero_add a) (sub_add_cancel b a)⟩
  have hmeet : leftAxis ⊓ thirdLine = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨a, b⟩ ⟨h, hd⟩
    have hb : b = 0 := h.2
    exact Prod.ext ((show a = b from hd).trans hb) hb
  have hx : finrank K leftAxis = 1 := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod]; simp
  have hxy : leftAxis ⊓ rightAxis = ⊥ := by simp [leftAxis, rightAxis]
  let dim (S : Submodule K (K × K)) := finrank K S
  have hnum : dim (leftAxis ⊓ (rightAxis ⊔ thirdLine)) = 1 :=
    (congrArg dim (show leftAxis ⊓ (rightAxis ⊔ thirdLine) = leftAxis by
      rw [hsum, inf_top_eq])).trans hx
  have hden : dim ((leftAxis ⊓ rightAxis) ⊔ (leftAxis ⊓ thirdLine)) = 0 := by
    rw [hxy, hmeet, bot_sup_eq]; exact finrank_bot _ _
  intro p
  constructor
  · intro h; have hd := h.finrank_inf_sup
    change dim _ = dim _ + p at hd
    rw [hnum, hden, zero_add] at hd; exact hd.symm
  · rintro rfl
    have h := hasNormalForm_defect leftAxis rightAxis thirdLine
    change HasNormalForm _ _ _ (dim _ - dim _) at h
    rwa [hnum, hden, Nat.sub_zero] at h

-- Coordinate masks running over all eight choices, together with two exceptional pairs.
private abbrev L := Fin 8 → ℚ
private abbrev P := Fin 2 → ℚ
private abbrev tag (k : ℕ) (i : Fin 8) := i.val.testBit k

example : ∀ a b c : Bool, ∃ i : Fin 8, tag 0 i = a ∧ tag 1 i = b ∧ tag 2 i = c := by decide

private def lines (k : ℕ) : Submodule ℚ L where
  carrier := {v | ∀ i, tag k i = false → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun t _ hx i hi => by simp [hx i hi]

private def diagonalPart : Submodule ℚ (P × P) where
  carrier := {v | v.1 = v.2}
  zero_mem' := rfl
  add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
  smul_mem' := fun t _ hx => congrArg (t • ·) hx

private abbrev A := (lines 0).prod ((⊤ : Submodule ℚ P).prod (⊥ : Submodule ℚ P))
private abbrev B := (lines 1).prod ((⊥ : Submodule ℚ P).prod (⊤ : Submodule ℚ P))
private abbrev C := (lines 2).prod diagonalPart

example : ∀ p, HasNormalForm A B C p ↔ p = 2 := by
  have h : HasNormalForm A B C 2 := by
    refine ⟨8, tag 0, tag 1, tag 2, LinearEquiv.refl ℚ _, ?_, ?_, ?_⟩
    · intro z; simp only [A, Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot,
        LinearEquiv.refl_apply]; rfl
    · intro z; simp only [B, Submodule.mem_prod, Submodule.mem_top, and_true, Submodule.mem_bot,
        LinearEquiv.refl_apply]; rfl
    · intro z; rfl
  intro p
  constructor
  · intro h'; have h₁ := h.finrank_inf_sup; have h₂ := h'.finrank_inf_sup; omega
  · rintro rfl; exact h

-- When two subspaces coincide there is no exceptional plane, even if the third is arbitrary.
example {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (U W : Submodule F E) : HasNormalForm U U W 0 := by
  let dim (S : Submodule F E) := finrank F S
  have h := hasNormalForm_defect U U W
  change HasNormalForm _ _ _ (dim _ - dim _) at h
  have h₁ : U ⊓ (U ⊔ W) = U := inf_eq_left.mpr le_sup_left
  have h₂ : (U ⊓ U) ⊔ (U ⊓ W) = U := by rw [inf_idem, sup_eq_left.mpr inf_le_left]
  rwa [h₁, h₂, Nat.sub_self] at h

end TripleNormalFormTest
