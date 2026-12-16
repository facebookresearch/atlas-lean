/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.FiniteSumAsymptotic

open Filter
open scoped Topology BigOperators

-- With shape one the limit kernel reduces to an ordinary exponential.
example : Tendsto
    (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) *
      ∑ k ∈ Finset.range (n + 1),
        Real.Gamma (1 + k) / (k.factorial : ℝ) * (1 - 1 / (n : ℝ)) ^ k)
    atTop (𝓝 (∫ x in (0 : ℝ)..1, Real.exp (-x))) := by
  simpa using (Real.langmuir_gamma_sum_asymptotic 1 1 zero_lt_one zero_lt_one
    1 (by norm_num) (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    tendsto_const_nhds (by simp)
    tendsto_const_nhds).1

-- The rescaling also covers an integrable power singularity at zero.
example : (∫ x in (0 : ℝ)..1, x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-2 * x)) =
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x in (0 : ℝ)..2,
      x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-x)) := by
  exact (Real.langmuir_gamma_sum_asymptotic (1 / 2) 2 (by norm_num) (by norm_num)
    1 (by norm_num) (fun _ => 1 / 2) (fun _ => 2) (by simp) (by simp)
    tendsto_const_nhds (by simp)
    tendsto_const_nhds).2
