/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.RandomAssignment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for random assignment with quotas

* Two agents and two object types `0` and `1`, both agents preferring `0`: with one copy of each
  type, giving each agent each type with probability `1/2` is a non-wasteful, sd-envy-free and
  ordinally fair random assignment, while giving agent `0` type `0` and agent `1` type `1` is not
  ordinally fair; with two copies of type `0`, the uniform one is wasteful and not sd-efficient, as
  giving both agents type `0` stochastically dominates it.
* One agent and the types `0`, `1` and the null object `2`: the mechanism that gives the agent
  type `0` when it is acceptable, and the null object otherwise, is individually rational and
  weakly truncation robust, so weakly invariant by the theorem.
-/

namespace MathlibExtTest.GameTheory.Matching.RandomAssignment

open Finset Function MathlibExt.Order MathlibExt.GameTheory.Matching.RandomAssignment

-- The preference ranking smaller indices first.
private def byIndex (n : ℕ) : StrictTotalOrder (Fin n) where
  lt b a := b < a
  irrefl a := lt_irrefl a
  trans h h' := h.trans h'
  total h := lt_or_gt_of_ne h

private theorem upperContour_byIndex (n : ℕ) (a : Fin n) :
    upperContour (byIndex n) a = univ.filter (fun b => b ≤ a) := by
  ext b
  rw [mem_upperContour, mem_filter]
  simp only [mem_univ, true_and]
  exact ⟨fun h => h.elim le_of_eq le_of_lt, fun h => h.eq_or_lt⟩

private theorem surplus_byIndex_zero (p : Fin 2 → ℝ) : surplus (byIndex 2) 0 p = p 0 := by
  rw [surplus, upperContour_byIndex]
  have : (univ.filter fun b : Fin 2 => b ≤ 0) = {0} := by decide
  rw [this, sum_singleton]

private theorem surplus_byIndex_one (p : Fin 2 → ℝ) : surplus (byIndex 2) 1 p = p 0 + p 1 := by
  rw [surplus, upperContour_byIndex]
  have : (univ.filter fun b : Fin 2 => b ≤ 1) = univ := by decide
  rw [this, Fin.sum_univ_two]

-- One copy of each of two types, and two copies of type `0`.
private def unitSupply : Supply (Fin 2) (Fin 2) where
  quota _ := 1
  quota_pos _ := Nat.one_pos
  card_le_sum := by simp

private def extraSupply : Supply (Fin 2) (Fin 2) where
  quota a := if a = 0 then 2 else 1
  quota_pos a := by split_ifs <;> norm_num
  card_le_sum := by simp [Fin.sum_univ_two]

private noncomputable def half : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

private theorem isRandomAssignment_half (S : Supply (Fin 2) (Fin 2)) (hq : ∀ a, 1 ≤ S.quota a) :
    IsRandomAssignment S half := by
  refine ⟨fun _ _ => by norm_num [half], fun a => ?_, fun _ => ?_⟩
  · have := hq a
    have h : (1 : ℝ) ≤ S.quota a := by exact_mod_cast this
    simp only [half, Fin.sum_univ_two]
    linarith
  · simp only [half, Fin.sum_univ_two]
    norm_num

-- With one copy of each type, the uniform random assignment is non-wasteful and sd-envy-free.
example : IsRandomAssignment unitSupply half := isRandomAssignment_half _ fun _ => le_rfl

example : IsNonWasteful unitSupply (fun _ => byIndex 2) half := by
  intro i a _ b hb
  have hb0 : b = 0 := by
    fin_cases a <;> fin_cases b <;> simp_all [byIndex]
  subst hb0
  simp [half, unitSupply]

example (pr : Fin 2 → StrictTotalOrder (Fin 2)) : IsSDEnvyFree pr half :=
  fun _ _ _ => le_rfl

example : IsOrdinallyFair (fun _ => byIndex 2) half :=
  fun _ _ _ _ => le_rfl

-- Giving agent `0` type `0` and agent `1` type `1` is not ordinally fair: agent `0` gets type `0`,
-- and its surplus there exceeds agent `1`'s.
private noncomputable def diagonal : Fin 2 → Fin 2 → ℝ := fun i a => if a = i then 1 else 0

example : ¬ IsOrdinallyFair (fun _ => byIndex 2) diagonal := by
  intro h
  have := h 0 0 1 (by norm_num [diagonal])
  rw [surplus_byIndex_zero, surplus_byIndex_zero] at this
  norm_num [diagonal] at this

-- With two copies of type `0`, it is wasteful and not sd-efficient.
private noncomputable def allZero : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 0 then 1 else 0

example : ¬ IsNonWasteful extraSupply (fun _ => byIndex 2) half := by
  intro h
  have := h 0 1 (by norm_num [half]) 0 (show (0 : Fin 2) < 1 by decide)
  simp [half, extraSupply] at this

example : ¬ IsSDEfficient extraSupply (fun _ => byIndex 2) half := by
  intro h
  refine h allZero ⟨fun i a => ?_, fun a => ?_, fun i => ?_⟩ (fun he => ?_) fun i a => ?_
  · simp only [allZero]
    split_ifs <;> norm_num
  · fin_cases a <;> simp [allZero, extraSupply]
  · simp [allZero]
  · have := congrFun (congrFun he 0) 0
    simp [allZero, half] at this
  · fin_cases a
    · change surplus (byIndex 2) 0 (half i) ≤ surplus (byIndex 2) 0 (allZero i)
      rw [surplus_byIndex_zero, surplus_byIndex_zero]
      norm_num [allZero, half]
    · change surplus (byIndex 2) 1 (half i) ≤ surplus (byIndex 2) 1 (allZero i)
      rw [surplus_byIndex_one, surplus_byIndex_one]
      norm_num [allZero, half]

/-! ### A mechanism with a null object -/

private def oneSupply : Supply (Fin 1) (Fin 3) where
  quota _ := 1
  quota_pos _ := Nat.one_pos
  card_le_sum := by simp

-- The agent gets type `0` when it prefers it to the null object `2`, and the null object
-- otherwise.
private noncomputable def zeroIfAcceptable (pr : Fin 1 → StrictTotalOrder (Fin 3)) (i : Fin 1)
    (b : Fin 3) : ℝ := by
  classical exact
    if b = 0 ∧ (pr i).lt 0 2 then 1 else if b = 2 ∧ ¬ (pr i).lt 0 2 then 1 else 0

private theorem isMechanism_zeroIfAcceptable : IsMechanism oneSupply zeroIfAcceptable := by
  classical
  intro pr
  refine ⟨fun i b => ?_, fun b => ?_, fun i => ?_⟩
  · unfold zeroIfAcceptable
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_one]
    unfold zeroIfAcceptable
    split_ifs <;> simp [oneSupply]
  · rw [Fin.sum_univ_three]
    unfold zeroIfAcceptable
    by_cases h : (pr i).lt 0 2 <;> simp [h]

private theorem isIndividuallyRational_zeroIfAcceptable :
    IsIndividuallyRational 2 zeroIfAcceptable := by
  classical
  intro pr i b hb
  unfold zeroIfAcceptable
  have h2 : b ≠ 2 := fun h => (pr i).irrefl 2 (h ▸ hb)
  by_cases h0 : b = 0
  · subst h0
    have : ¬ (pr i).lt 0 2 := fun h => (pr i).irrefl 0 ((pr i).trans h hb)
    simp [this]
  · simp [h0, h2]

private theorem isWeaklyTruncationRobust_zeroIfAcceptable :
    IsWeaklyTruncationRobust 2 zeroIfAcceptable := by
  classical
  intro pr i b r ht hb
  have hupd : update pr i r i = r := update_self i r pr
  unfold zeroIfAcceptable
  rw [hupd]
  have h2 : b ≠ 2 := fun h => r.irrefl 2 (h ▸ hb)
  by_cases h0 : b = 0
  · subst h0
    -- Type `0` stays acceptable at the original preference.
    have h0r : (pr i).lt 0 2 := by
      have hmem := ht.1 (mem_upperContour.2 (Or.inr hb))
      rcases mem_upperContour.1 hmem with h | h
      · exact absurd h (by decide)
      · exact h
    simp [hb, h0r]
  · simp [h0, h2]

-- By the theorem, the mechanism is weakly invariant.
example : IsWeaklyInvariant zeroIfAcceptable :=
  (isWeaklyTruncationRobust_of_isWeaklyInvariant_and_converse
    isMechanism_zeroIfAcceptable 2).2 isIndividuallyRational_zeroIfAcceptable
    isWeaklyTruncationRobust_zeroIfAcceptable

end MathlibExtTest.GameTheory.Matching.RandomAssignment
