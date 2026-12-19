/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.PositiveVariationSelection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation Finset

private noncomputable def low (n : ℕ) : ℝ := if n = 0 ∨ n = 2 then 0 else 3

-- No individual gap exceeds two, even when a step skips points.
example (x y : ℕ) : max 0 (low y - (low x + 1)) ≤ 2 := by
  unfold low
  split_ifs <;> norm_num

-- The intervals alternate between [0,1] and [3,4] before settling at [3,4].
-- Each single step costs at most two, but two separated rises force a budget of four.
example (V : ℝ) :
    (∃ f : ℕ → ℝ, (∀ x, low x ≤ f x ∧ f x ≤ low x + 1) ∧
      ∀ (n : ℕ) (p : ℕ → ℕ), (∀ k < n, p k ≤ p (k + 1)) →
        ∑ k ∈ range n, max 0 (f (p (k + 1)) - f (p k)) ≤ V) ↔ 4 ≤ V := by
  rw [exists_selection_positive_variation_iff low (fun x => low x + 1) (fun _ => V)]
  constructor
  · intro h
    have hv := h 3 id (fun k _ => Nat.le_succ k)
    norm_num [sum_range_succ, low] at hv
    exact hv
  · intro hv n p hp
    let paid (k : ℕ) : ℝ := if k = 0 then 0 else if k ≤ 2 then 2 else 4
    have step (x y : ℕ) (h : x ≤ y) :
        max 0 (low y - (low x + 1)) ≤ paid y - paid x := by
      unfold low paid
      split_ifs <;> first | omega | norm_num
    calc
      _ ≤ ∑ k ∈ range n, (paid (p (k + 1)) - paid (p k)) :=
        sum_le_sum fun k hk => step _ _ (hp k (mem_range.mp hk))
      _ = paid (p n) - paid (p 0) := sum_range_sub (fun k => paid (p k)) n
      _ ≤ 4 := by unfold paid; split_ifs <;> norm_num
      _ ≤ V := hv

-- Even for a nonconstant budget, the gap tests rule out reversed intervals and
-- a negative budget at any point, without separate hypotheses on the bounds.
example {X : Type*} [Preorder X] (L U B : X → ℝ)
    (test : ∀ (n : ℕ) (p : ℕ → X), (∀ k < n, p k ≤ p (k + 1)) →
      ∑ k ∈ range n, max 0 (L (p (k + 1)) - U (p k)) ≤ B (p n)) (x : X) :
    L x ≤ U x ∧ 0 ≤ B x := by
  obtain ⟨f, hf, h⟩ := (exists_selection_positive_variation_iff L U B).mpr test
  exact ⟨(hf x).1.trans (hf x).2, by simpa using h 0 (fun _ => x) (by simp)⟩

end MathlibExtTest.Analysis.Approximation
