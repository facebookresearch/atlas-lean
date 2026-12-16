/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.PoissonSteinSolution

namespace MathlibExtTest.Probability.PoissonSteinSolution

open Real ProbabilityTheory
open MathlibExt.Probability.Statistics.PoissonLikelihood
open scoped Nat

/-! ### The Poisson weights: the recursion in product form and the sum

The weights are the repository's `poissonLik`, whose own lemmas are tested with it. -/

/-- The recursion holds for a negative `r` too: `2 w(2) = -w(1)` for `r = -1`. -/
example : 2 * poissonLik (-1) 2 = -poissonLik (-1) 1 := by
  have h := succ_mul_poissonLik_succ (-1) 1
  norm_num at h
  exact h

/-- With `n = 0` it reads `w(1) = r w(0)`, that is `e^{-r} r = r e^{-r}`. -/
example (r : ℝ) : poissonLik r 1 = r * poissonLik r 0 := by
  simpa using succ_mul_poissonLik_succ r 0

/-- For a negative `r` the weights still sum to `1`, although some of them are negative. -/
example : HasSum (poissonLik (-3)) 1 :=
  hasSum_poissonLik (-3)

example : poissonLik (-3) 1 < 0 := by
  simp only [poissonLik, neg_neg, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  nlinarith [exp_pos 3]

/-- For a nonnegative mean the sum is the total mass of Mathlib's Poisson law. -/
example (r : NNReal) : ∑' n, poissonLik r n = (poissonMeasure r).real Set.univ := by
  rw [(hasSum_poissonLik r).tsum_eq, MeasureTheory.probReal_univ]

/-! ### Poisson means of functions with values in `[0, 1]` -/

/-- The indicator of the even numbers. -/
private noncomputable def evens : ℕ → ℝ := Set.indicator {n | Even n} 1

private theorem evens_mem (n : ℕ) : evens n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : Even n <;> simp [evens, h]

/-- The Poisson mean of the indicator of the even numbers converges. -/
example : Summable fun n => poissonLik 3 n * evens n :=
  summable_poissonLik_mul (by norm_num) evens_mem

/-- With mean `3`, the terms of the Poisson mean of `evens` up to `1` add up to `e^{-3}`, which
lies between `0` and `P(Z ≤ 1) = 4 e^{-3}`. -/
example : ∑ v ∈ Finset.range (1 + 1), poissonLik 3 v * evens v = exp (-3) ∧
    poissonCDF 3 1 = 4 * exp (-3) ∧
    ∑ v ∈ Finset.range (1 + 1), poissonLik 3 v * evens v ∈ Set.Icc 0 (poissonCDF 3 1) := by
  refine ⟨?_, ?_, sum_range_poissonLik_mul_mem_Icc (by norm_num) evens_mem 1⟩
  · simp [Finset.sum_range_succ, poissonLik, evens]
  · simp [Finset.sum_range_succ, poissonCDF]
    ring

/-- For any function with values in `[0, 1]`, the tail beyond `0` of its Poisson mean is at most
`P(Z ≥ 1) = 1 - e^{-r}`. -/
example (r : ℝ) (hr : 0 ≤ r) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) :
    ∑' v, poissonLik r (v + 1) * u (v + 1) ≤ 1 - exp (-r) := by
  have ht : ∑' v, poissonLik r (v + 1) = 1 - exp (-r) := by
    have h := (hasSum_poissonLik r).summable.sum_add_tsum_nat_add 1
    rw [(hasSum_poissonLik r).tsum_eq, Finset.sum_range_one] at h
    have h0 : poissonLik r 0 = exp (-r) := by simp [poissonLik]
    linarith
  exact ht ▸ (tsum_poissonLik_mul_nat_add_mem_Icc hr hu 1).2

/-! ### The upper Stirling bound -/

/-- At `n = 1` the bound is an equality. -/
example : exp 1 * √(1 : ℕ) * ((1 : ℕ) / exp 1) ^ 1 = (1 ! : ℝ) := by
  simp [(exp_pos 1).ne']

example : (5 ! : ℝ) ≤ exp 1 * √(5 : ℕ) * ((5 : ℕ) / exp 1) ^ 5 :=
  Stirling.factorial_le_exp_one_mul_sqrt_mul_div_pow (by norm_num)

/-! ### Tails of the Poisson law -/

/-- With mean `0` all the mass sits at `0`: `P(Z ≤ 0) = 1` and the upper tail is `0`. -/
example : poissonCDF 0 0 = 1 ∧ ∑' n, poissonLik 0 (n + (0 + 1)) = 0 := by
  have h := poissonCDF_add_tsum 0 0
  have h0 : poissonCDF 0 0 = 1 := by simp [poissonCDF]
  exact ⟨h0, by linarith⟩

/-- For a negative mean, where some weights are negative, the identity still holds: `r = -1`. -/
example : poissonCDF (-1) 2 + ∑' n, poissonLik (-1) (n + (2 + 1)) = 1 :=
  poissonCDF_add_tsum (-1) 2

/-- With mean `2` and `k = 1`: `(2 - 1) P(Z ≤ 1) ≤ 2 P(Z = 1)`. -/
example : ((2 : ℝ) - (1 : ℕ)) * poissonCDF 2 1 ≤ 2 * poissonLik 2 1 :=
  sub_mul_poissonCDF_le zero_le_two 1

/-- With mean `0` the upper tail vanishes, so the upper-tail inequality reads `0 ≤ 0`. -/
example (k : ℕ) : ((k : ℝ) + 1 - 0) * ∑' n, poissonLik 0 (n + (k + 1)) ≤
    0 * poissonLik 0 k :=
  sub_mul_tsum_poissonLik_le le_rfl k

/-- `√4 = 2`, so the factor `1 ∧ 1.4 r^{-1/2}` is `0.7` for `r = 4`. -/
private theorem min_one_div_sqrt_four : min 1 (1.4 / √(4 : ℝ)) = 0.7 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- With mean `4` and `k = 4`, near the mean: `P(Z ≤ 4) P(Z > 4) ≤ 0.7 · 4 P(Z = 4)`. -/
example : poissonCDF 4 4 * ∑' n, poissonLik 4 (n + (4 + 1)) ≤ 0.7 * (4 * poissonLik 4 4) := by
  have h := poissonCDF_mul_tsum_le (r := 4) (by norm_num) 4
  rwa [min_one_div_sqrt_four] at h

/-! ### The solution of the Stein equation -/

example (r : ℝ) (u : ℕ → ℝ) : poissonSteinSolution r u 0 = 0 :=
  rfl

/-- For a constant function the solution vanishes, as the mean of a constant is the constant. -/
example (r c : ℝ) (x : ℕ) : poissonSteinSolution r (fun _ => c) x = 0 := by
  cases x with
  | zero => rfl
  | succ x =>
    have hc : ∑' n, poissonLik r n * c = c := by
      rw [tsum_mul_right, (hasSum_poissonLik r).tsum_eq, one_mul]
    simp [poissonSteinSolution, hc]

/-- At `x = 0` the formula through the distribution function reads `f(1) = (u(0) - E u(Z)) / r`,
as `P(Z ≤ 0) = P(Z = 0)`. -/
example (r : ℝ) (hr : 0 < r) (u : ℕ → ℝ) :
    poissonSteinSolution r u 1 = (u 0 - ∑' n, poissonLik r n * u n) / r := by
  rw [poissonSteinSolution_succ, poissonCDF_zero_right]
  have h0 : poissonLik r 0 = exp (-r) := by simp [poissonLik]
  rw [Finset.sum_range_one, h0]
  field_simp [(exp_pos (-r)).ne']

/-- The mean of the indicator of `{0}` is `e^{-r}`. -/
private theorem tsum_poissonLik_mul_indicator_zero (r : ℝ) :
    ∑' n, poissonLik r n * Set.indicator {0} (1 : ℕ → ℝ) n = exp (-r) := by
  rw [tsum_eq_single 0 fun n hn => by simp [hn]]
  simp [poissonLik]

/-- For the indicator of `{0}` the value at `1` is `(1 - e^{-r}) / r`. -/
example (r : ℝ) (hr : 0 < r) :
    poissonSteinSolution r (Set.indicator {0} 1) 1 = (1 - exp (-r)) / r := by
  simp only [poissonSteinSolution, tsum_poissonLik_mul_indicator_zero]
  have := (exp_pos (-r)).ne'
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Set.mem_singleton_iff,
    Set.indicator_of_mem, Pi.one_apply, poissonLik, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one]
  field_simp

/-- The Stein equation at `x = 0` for the indicator of `{0}`: `r f(1) = 1 - e^{-r}`. -/
example (r : ℝ) (hr : 0 < r) :
    r * poissonSteinSolution r (Set.indicator {0} 1) 1 = 1 - exp (-r) := by
  have h := poissonSteinSolution_eq hr (Set.indicator {0} 1) 0
  rw [tsum_poissonLik_mul_indicator_zero] at h
  simpa using h

/-- For mean `4` and any function with values in `[0, 1]`, the solution is at most `0.7` in
absolute value. -/
example (u : ℕ → ℝ) (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    |poissonSteinSolution 4 u x| ≤ 0.7 := by
  have h := abs_poissonSteinSolution_le (r := 4) (by norm_num) hu x
  rwa [min_one_div_sqrt_four] at h

end MathlibExtTest.Probability.PoissonSteinSolution
