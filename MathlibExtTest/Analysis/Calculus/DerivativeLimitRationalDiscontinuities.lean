/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DerivativeLimitRationalDiscontinuities
import Mathlib.Data.Rat.Denumerable
import Mathlib.NumberTheory.Real.Irrational

open Filter Set Topology

-- Uniform smallness: eventually every value of `f_n` is below `1 / 10` in absolute value.
example : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x / (1 + ((n : ℝ) * x) ^ 2)| < 1 / 10 := by
  have h := Metric.tendstoUniformly_iff.mp Real.tendstoUniformly_div_one_add_sq (1 / 10)
    (by norm_num)
  filter_upwards [h] with n hn x
  simpa [Real.dist_eq, abs_sub_comm] using hn x

-- The derivative bound at a sample point, and the limit `1` of the derivatives at the origin.
example : |deriv (fun y : ℝ ↦ y / (1 + ((3 : ℕ) * y) ^ 2)) 5| ≤ 1 :=
  Real.abs_deriv_le_one_and_tendsto_deriv.1 3 5

example : Tendsto (fun n : ℕ ↦ deriv (fun y : ℝ ↦ y / (1 + ((n : ℝ) * y) ^ 2)) 0) atTop
    (𝓝 1) := by
  simpa using Real.abs_deriv_le_one_and_tendsto_deriv.2.1 0

-- At a nonzero point the derivatives tend to zero, so the limit is discontinuous at the origin.
example : Tendsto (fun n : ℕ ↦ deriv (fun y : ℝ ↦ y / (1 + ((n : ℝ) * y) ^ 2)) 2) atTop
    (𝓝 0) := by
  simpa using Real.abs_deriv_le_one_and_tendsto_deriv.2.1 2

-- The uniform estimate does not need an enumeration: the natural numbers as translation points.
example : TendstoUniformly (fun (n : ℕ) (x : ℝ) ↦ ∑ k ∈ Finset.range n,
    (1 / 2 : ℝ) ^ (k + 1) * ((x - (k : ℚ)) / (1 + ((n : ℝ) * (x - (k : ℚ))) ^ 2))) 0 atTop :=
  Real.tendstoUniformly_sum_translates fun k ↦ (k : ℚ)

-- With an actual enumeration of the rationals, the limit is nonzero at `0` and continuous
-- at the irrational `√2`.
example : ∃ ψ : ℝ → ℝ, ψ 0 ≠ 0 ∧ ContinuousAt ψ (Real.sqrt 2) ∧ ¬ ContinuousAt ψ (1 / 2) := by
  obtain ⟨ψ, -, hdisc, hcont, hne⟩ := Real.exists_tendsto_deriv_sum_translates
    (Denumerable.eqv ℚ).symm (Denumerable.eqv ℚ).symm.bijective
  refine ⟨ψ, by simpa using hne 0, hcont _ irrational_sqrt_two, ?_⟩
  simpa using hdisc (1 / 2)
