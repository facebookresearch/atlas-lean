/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.DualSupportJumpSets
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Independent repetition blocks of unequal lengths

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161; the code, its higher weights and reflected dual example below test the local hierarchy, not a worked example in the exercises.
-/

open Finset Module Cslib.CodingTheory LinearCode.SupportJumps
private abbrev K := ZMod 2
private abbrev W := Fin 5 → K
private abbrev valid (x : W) := x 0 = x 1 ∧ x 2 = x 3 ∧ x 3 = x 4
private def blocks : LinearCode K (Fin 5) where
  carrier := {x | valid x}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := fun h g ↦ ⟨congrArg₂ (· + ·) h.1 g.1, congrArg₂ (· + ·) h.2.1 g.2.1,
    congrArg₂ (· + ·) h.2.2 g.2.2⟩
  smul_mem' := fun c _ h ↦ ⟨congrArg (c * ·) h.1, congrArg (c * ·) h.2.1, congrArg (c * ·) h.2.2⟩
private def tab (s : ℕ) := (univ.powersetCard s).sup fun S : Finset (Fin 5) ↦
  Nat.log 2 (univ.filter fun x : W ↦ valid x ∧ ∀ i ∉ S, x i = 0).card
private lemma calc_profile (s : ℕ) : profile blocks s = tab s := by
  classical
  apply sup_congr rfl; intro S _; let D := blocks ⊓ box K S
  have h := Module.natCard_eq_pow_finrank (K := K) (V := D)
  change Nat.card {x : W // valid x ∧ ∀ i ∉ S, x i = 0} = _ at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card, ZMod.card] at h
  rw [h, Nat.log_pow (by decide : 1 < 2)]

-- Either full block yields one dimension. Both independent words together use all five sites.
private lemma primal : weights blocks = {2, 5} := by
  ext s; rw [(jumps blocks).2]; simp_rw [calc_profile]; simp only [Fintype.card_fin]
  by_cases h : 0 < s ∧ s ≤ 5
  · obtain ⟨h₁, h₂⟩ := h; interval_cases s <;> decide
  · simp only [mem_insert, mem_singleton]; omega

-- Dual words have even parity in each of the two blocks. Their three weights reflect to
-- 4, 3 and 1, filling exactly the gaps of the primal hierarchy. The unreflected sets overlap.
example : weights blocks = {2, 5} ∧ weights (LinearCode.dual blocks) = {2, 3, 5} := by
  refine ⟨primal, ?_⟩; ext s
  obtain ⟨dis, U⟩ := partition (LinearCode.dual blocks)
  rw [LinearCode.dual_dual, primal] at dis U
  have im : ({2, 5} : Finset ℕ).image (fun d ↦ Fintype.card (Fin 5) + 1 - d) = {1, 4} := by decide
  rw [im] at dis U; constructor
  · intro h; have i := U ▸ mem_union_left {1, 4} h
    have nd : s ∉ ({1, 4} : Finset ℕ) := fun h' ↦ disjoint_left.mp dis h h'
    simp only [mem_Icc, Fintype.card_fin, mem_insert, mem_singleton] at i nd ⊢; omega
  · intro h; have h' : s ∈ Icc 1 (Fintype.card (Fin 5)) ∧ s ∉ ({1, 4} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, mem_Icc, Fintype.card_fin] at h ⊢; omega
    rw [← U, mem_union] at h'; exact h'.1.resolve_right h'.2

-- Independently check the dot-product description of the dual on all 32 binary words.
example : ∀ w : W, w ∈ LinearCode.dual blocks ↔ w 0 + w 1 = 0 ∧ w 2 + w 3 + w 4 = 0 := by
  simp only [LinearCode.mem_dual]
  change ∀ w : W, (∀ c : W, valid c → w ⬝ᵥ c = 0) ↔ _
  decide
