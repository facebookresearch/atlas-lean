/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.ExponentialPoissonMartingale

/-! # The doubling tilt and a past-event identity -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (hr : 0 < r)
  (hm : ∀ t, Measurable (N t))

-- At θ = log 2, the exponential is 2^N with normalizing factor exp(-rt).
private lemma doubling (n : ℕ) (t : ℝ≥0) :
    exp (log 2 * n - (r : ℝ) * t * (exp (log 2) - 1)) =
      (2 : ℝ)^n * exp (-(r * (t : ℝ))) := by
  rw [exp_log (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg, exp_add, mul_comm (log 2),
    exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

example (t : ℝ≥0) : (∫ ω, (2 : ℝ)^(N t ω) * exp (-(r * (t : ℝ))) ∂P) = 1 := by
  simpa only [doubling] using (hN.exponential_martingale hr hm (log 2)).2 t

-- The two weighted counts have equal integrals on every event observable by the earlier time.
example {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[naturalFiltration (fun u ω ↦ (N u ω : ℝ))
        (fun u ↦ (measurable_of_countable _).comp (hm u)) s] A) :
    (∫ ω in A, (2 : ℝ)^(N t ω) * exp (-(r * (t : ℝ))) ∂P) =
      ∫ ω in A, (2 : ℝ)^(N s ω) * exp (-(r * (s : ℝ))) ∂P := by
  simpa only [doubling] using
    ((hN.exponential_martingale hr hm (log 2)).1.setIntegral_eq hst hA).symm
