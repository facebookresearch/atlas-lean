/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LexMinimalExtensionPreperiod

open Finset MetaMathlibExt

private def alternating (j : ℕ) : ℕ := 2 * (j % 2)

-- The prefix sum is two per completed pair, with no contribution from a trailing zero.
private theorem alternating_sum (n : ℕ) : ∑ j ∈ range n, alternating j = 2 * (n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    dsimp [alternating]
    omega

-- The partial sums are superadditive. At lengths greater than two, splitting off a
-- pair attains equality, so the alternating sequence really is lex-minimal above (0, 2).
private theorem alternating_isLexMinimal : IsLexMinimalExtensionOf alternating 2 := by
  have hadd (a b : ℕ) : (∑ j ∈ range a, alternating j) + (∑ j ∈ range b, alternating j) ≤
      ∑ j ∈ range (a + b), alternating j := by
    simp only [alternating_sum]
    omega
  refine (isLexMinimalExtensionOf_iff_forall_lt (by decide) (fun a b _ _ _ => hadd a b)).mpr ?_
  intro n hn
  refine ⟨fun a b _ _ h => h ▸ hadd a b, ⟨2, n - 2, by decide, by omega, by omega, ?_⟩⟩
  simp only [alternating_sum]
  omega

-- At lengths one and two the sums are respectively zero and two, so length two wins.
private theorem alternating_max : 2 ∈ maxAverageIndices alternating 2 := by
  refine mem_maxAverageIndices_iff.mpr ⟨by decide, fun i hi => ?_⟩
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
  have h : i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl <;> simp only [alternating_sum] <;> decide

-- The bound for m = k = 2 is six. Check both the sum increment and the entry period
-- directly, including the boundary and the next index, not by applying either theorem.
example (n : ℕ) (_ : 2 * (2 * (2 + 1) / 2) ≤ n) :
    (∑ j ∈ range (n + 2), alternating j) = (∑ j ∈ range n, alternating j) + 2 := by
  simp only [alternating_sum]
  omega

example : ∃ p : ℕ, 0 < p ∧ ∀ j, 2 * (2 * (2 + 1) / 2) ≤ j →
    alternating (j + p) = alternating j := by
  refine ⟨2, by decide, fun j _ => ?_⟩
  simp [alternating, Nat.add_mod_right]

example : alternating 6 = 0 ∧ alternating 7 = 2 ∧ alternating 8 = 0 := by decide

example (n : ℕ) (hn : 6 ≤ n) :
    (∑ j ∈ range (n + 2), alternating j) = (∑ j ∈ range n, alternating j) + 2 := by
  simpa [alternating_sum 2] using
    alternating_isLexMinimal.prefixSum_add_eq_of_preperiod_bound alternating_max (n := n) hn

example : ∃ p : ℕ, 0 < p ∧ ∀ j, 6 ≤ j → alternating (j + p) = alternating j :=
  alternating_isLexMinimal.exists_period_from_preperiod_bound alternating_max
