/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.UniformCycleExcedanceRecurrence
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.IntervalCases

/-! # Perfect matchings and triples of three-cycles -/

open MetaMathlibExt

-- For two and three points the support of the circular excedance distribution is small.
private lemma circular_vanish {n k : ℕ} (h : n < k) : circularEulerian n k = 0 := by
  unfold circularEulerian
  apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr
  intro σ _ he
  have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ i < σ i)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  change excedanceCount n σ ≤ n at hle
  exact (Nat.not_le_of_lt h) (he.2 ▸ hle)

private lemma two_support (i : ℕ) : circularEulerian 2 i = if i = 1 then 1 else 0 := by
  rcases i with _ | (_ | (_ | i)) <;> first | decide | rw [circular_vanish (by omega)]; simp

-- Choosing the partner of the largest label recovers the odd double factorial, not a
-- power of two or a count of ordered pairs of edges.
example (k : ℕ) : rCycleStirlingEulerian 2 (2 * k + 2) (k + 1) = (2 * k + 1).doubleFactorial := by
  induction k with
  | zero => exact rCycleStirlingEulerian_small.2.1
  | succ k ih =>
    have h := rCycleStirlingEulerian_succ 2 (2 * k + 3) (k + 2) (by decide) (by omega)
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)] at h
    · have hdf := Nat.doubleFactorial_add_two (2 * k + 1)
      norm_num [two_support] at h
      rw [show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by omega,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hdf, h, ih]
    · intro i _ hi; simp [two_support, hi]

private lemma three_support (i : ℕ) : circularEulerian 3 i =
    (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) := by
  rcases i with _ | (_ | (_ | (_ | i))) <;> first | decide | rw [circular_vanish (by omega)]; simp

private lemma three_step {n m : ℕ} (hm : m ≤ n) :
    rCycleStirlingEulerian 3 (n + 1) m = n.choose 2 *
      ((if 1 ≤ m then rCycleStirlingEulerian 3 (n - 2) (m - 1) else 0) +
       (if 2 ≤ m then rCycleStirlingEulerian 3 (n - 2) (m - 2) else 0)) := by
  rw [rCycleStirlingEulerian_succ _ _ _ (by decide) hm]
  simp [three_support, add_mul, Finset.sum_add_distrib, ite_mul]

-- Three three-cycles on nine labels can give 3, 4, 5 or 6 excedances.
-- Evaluate the recurrence twice; no enumeration of the 9! permutations is needed.
example : (rCycleStirlingEulerian 3 9 3, rCycleStirlingEulerian 3 9 4,
    rCycleStirlingEulerian 3 9 5, rCycleStirlingEulerian 3 9 6) = (280, 840, 840, 280) := by
  have small (m : ℕ) (hm : m ≤ 5) : rCycleStirlingEulerian 3 3 m =
      if m = 1 ∨ m = 2 then 1 else 0 := by interval_cases m <;> decide
  have nine (m : ℕ) (hm : m ≤ 8) := three_step (n := 8) hm
  have six (m : ℕ) (hm : m ≤ 5) := three_step (n := 5) hm
  simp (disch := decide) [nine, six, small, Nat.choose]

-- Too few labels for even one cycle: the binomial factor kills the term even though
-- the size of the complementary permutation is defined by truncated subtraction.
example {r n m : ℕ} (hr : n + 1 < r) (hm : m ≤ n) : rCycleStirlingEulerian r (n + 1) m = 0 := by
  rw [rCycleStirlingEulerian_succ r n m (by omega) hm, Nat.choose_eq_zero_of_lt (by omega),
    zero_mul]

-- At `r = 2` and `n = m = 1` the block of the largest label is the whole set, so the complement
-- is empty: the recurrence gives `C(1,1) · C₂,₁ · A⁽²⁾₀,₀ = 1`, the single transposition.
example : rCycleStirlingEulerian 2 (1 + 1) 1 = 1 := by
  have h := rCycleStirlingEulerian_succ 2 1 1 (by decide) le_rfl
  norm_num [two_support, rCycleStirlingEulerian_small.1] at h
  exact h
