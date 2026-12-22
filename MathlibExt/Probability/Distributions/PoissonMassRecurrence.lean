/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.Statistics.PoissonLikelihood
import Mathlib.Tactic.LinearCombination

/-! # Identifying a discrete Poisson law from its adjacent masses -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

private lemma poisson_step (r : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  have h := MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_succ (r : ℝ) n
  simp only [poissonMeasure_real_singleton]
  unfold MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik at h
  exact (mul_comm _ _).trans (((eq_div_iff (by positivity)).mp h).trans (mul_comm _ _))

/-- Let `r ≥ 0`, let `a` be real, and let a real sequence `f` sum to `a`. It consists of `a`
  times the Poisson singleton masses of mean `r` if and only if `(n+1) f(n+1) = r f(n)` for
  every natural `n`. This also covers zero mean, zero total mass and signed weights.

Sources: Martin Jansen, arXiv:1403.3265v1, §4.5, (4.1) (probability case with positive mean);
the scaled form and zero cases are derived here. -/
theorem eq_mul_poissonMeasure_real_singleton_iff (r : ℝ≥0) {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) :
    (∀ n : ℕ, f n = a * (poissonMeasure r).real {n}) ↔
      ∀ n : ℕ, (n + 1 : ℝ) * f (n + 1) = (r : ℝ) * f n := by
  let q := fun k : ℕ => (poissonMeasure r).real {k}
  constructor
  · intro he n
    rw [he n, he (n + 1)]
    linear_combination a * poisson_step r n
  intro hstep n
  have h0 : 0 < q 0 := by simp [q, poissonMeasure_real_singleton, Real.exp_pos]
  have scale (k : ℕ) : f k * q 0 = f 0 * q k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      apply mul_left_cancel₀ (show (k + 1 : ℝ) ≠ 0 by positivity)
      have hq : (k + 1 : ℝ) * q (k + 1) = (r : ℝ) * q k := poisson_step r k
      linear_combination q 0 * hstep k - f 0 * hq + (r : ℝ) * ih
  have hs : HasSum (fun k => f 0 * q k) (a * q 0) :=
    (hf.mul_right (q 0)).congr_fun fun k => (scale k).symm
  have hq : HasSum q 1 := by
    simpa only [q, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have hbase : a * q 0 = f 0 := by simpa using hs.unique (hq.mul_left (f 0))
  change f n = a * q n
  apply mul_right_cancel₀ h0.ne'
  linear_combination scale n - q n * hbase

end ProbabilityTheory
