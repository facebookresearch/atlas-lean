/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BernoulliBothOutcomes
import Mathlib.Tactic.NormNum

/-!
# Tests for independent Bernoulli trials with both outcomes

The kernel `j ↦ setBer(Iio j, p)` at `0` and `2` trials, one, two and three trials, the two-trial
bound at `p = 0` and `p = 1`, and the equality case of the weighted bound for numbers of trials
concentrated on two and on three.
-/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

-- With no trials the set of successes is empty, and with two it has the law `setBer(Iio 2, p)`.
example (p : I) : setBernoulliIioKernel p 0 = Measure.dirac ∅ := by
  rw [setBernoulliIioKernel_apply, show Iio (0 : ℕ) = ∅ from Iio_eq_empty_iff.2 isMin_bot,
    setBernoulli_empty]

example (p : I) : setBernoulliIioKernel p 2 = setBer(Iio 2, p) := by
  simp

example (p : I) : ProbabilityTheory.IsMarkovKernel (setBernoulliIioKernel p) :=
  inferInstance

-- A single trial never shows both outcomes.
example (p : I) :
    setBer(Iio 1, p).real {S | (∃ i < 1, i ∈ S) ∧ ∃ i < 1, i ∉ S} = 0 := by
  rw [setBernoulli_real_exists_mem_and_exists_not_mem p one_ne_zero]
  ring

-- Two trials show both outcomes with probability `2p(1 - p)`.
example (p : I) :
    setBer(Iio 2, p).real {S | (∃ i < 2, i ∈ S) ∧ ∃ i < 2, i ∉ S} = 2 * p * (1 - p) := by
  rw [setBernoulli_real_exists_mem_and_exists_not_mem p two_ne_zero]
  ring

-- Three fair trials show both outcomes with probability `1 - 1 / 8 - 1 / 8 = 3 / 4`, more than
-- the `1 / 2` of two.
example : setBer(Iio 3, (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
    {S | (∃ i < 3, i ∈ S) ∧ ∃ i < 3, i ∉ S} = 3 / 4 := by
  rw [setBernoulli_real_exists_mem_and_exists_not_mem _ three_ne_zero]
  norm_num

example : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) < 1 - (1 / 2) ^ 3 - (1 - 1 / 2) ^ 3 :=
  two_mul_mul_one_sub_lt_one_sub_pow_sub_pow (by norm_num) (by norm_num) le_rfl

-- The bound `2p(1 - p) ≤ h_j(p)` holds at the ends `p = 0` and `p = 1`, where both sides vanish
-- for `j ≥ 1`.
example (j : ℕ) (hj : 2 ≤ j) : 2 * (0 : ℝ) * (1 - 0) ≤ 1 - 0 ^ j - (1 - 0) ^ j :=
  (two_mul_mul_one_sub_le_one_sub_pow_sub_pow le_rfl zero_le_one hj).2

example (j : ℕ) (hj : 2 ≤ j) : 2 * (1 : ℝ) * (1 - 1) ≤ 1 - 1 ^ j - (1 - 1) ^ j :=
  (two_mul_mul_one_sub_le_one_sub_pow_sub_pow zero_le_one le_rfl hj).2

-- When two trials are always made, the weighted bound is attained.
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, (Measure.dirac 2 : Measure ℕ).real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) =
      2 * p * (1 - p) * (Measure.dirac 2 : Measure ℕ).real (Ici 2) := by
  rw [tsum_eq_mul_measureReal_Ici_two_iff _ hp0 hp1]
  simp

-- When three trials are always made, it is strict.
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, (Measure.dirac 3 : Measure ℕ).real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) ≠
      2 * p * (1 - p) * (Measure.dirac 3 : Measure ℕ).real (Ici 2) := by
  rw [Ne, tsum_eq_mul_measureReal_Ici_two_iff _ hp0 hp1]
  simp
