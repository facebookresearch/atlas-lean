/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SummaryGeneticCorrelationAttenuation
import Mathlib.Tactic.NormNum

/-!
# Tests for the attenuation of summary-statistic genetic correlation
-/

open Real Filter Topology Domains.Biology.StatisticalGenetics.SummaryGeneticCorrelationAttenuation

-- With `n₁ = 3`, `p = 1`, `h² = 1`: `A = √(3/4)`, so `A² = 3/4`; using `p` in place of `p/h²` at
-- `h² = 1/2` would give `3/4` instead of `3/5`.
example : attenuation 3 1 1 ^ 2 = 3 / 4 := by
  unfold attenuation; rw [sq_sqrt (by norm_num)]; norm_num

example : attenuation 3 1 (1 / 2) ^ 2 = 3 / 5 := by
  unfold attenuation; rw [sq_sqrt (by norm_num)]; norm_num

-- No SNPs, no attenuation; with SNPs, strict attenuation.
example : attenuation 5 0 1 = 1 := by unfold attenuation; norm_num

example : attenuation 5 2 1 < 1 := attenuation_lt_one (by norm_num) (by norm_num) (by norm_num)

-- The correction inverts the attenuation, including the target heritability.
example : attenuation 3 1 (1 / 2) * √(1 / 4) * corrFactor 3 1 (1 / 2) (1 / 4) = 1 :=
  corrFactor_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The corrected estimator recovers `φ` exactly when the additive error is zero.
example : (attenuation 3 1 (1 / 2) * √(1 / 4) * (2 / 5) + 0) * corrFactor 3 1 (1 / 2) (1 / 4) =
    2 / 5 := by
  rw [corrected_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring

-- Under `p = 2 n₁^(1/2)` with `h²_α = 1`, `h²_η = 1/2`, the factor is at most `√6`.
example : corrFactor 4 (2 * (4 : ℝ) ^ (1 / 2 : ℝ)) 1 (1 / 2) ≤ √((1 + 2 / 1) / (1 / 2)) :=
  corrFactor_le_of_power (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Along `n₁ = k + 1`, `p = 1`, an error `1/(k+1)` vanishes after correction.
example : Tendsto (fun k : ℕ => (attenuation ((k : ℝ) + 1) 1 1 * √1 * (1 / 3) + 1 / ((k : ℝ) + 1)) *
    corrFactor ((k : ℝ) + 1) 1 1 1) atTop (𝓝 (1 / 3)) := by
  refine corrected_tendsto (C := √2) (fun k => by positivity) (fun _ => by norm_num) one_pos
    one_pos (1 / 3) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  unfold corrFactor
  apply sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

-- The two-trait correction.
example : attenuation 3 1 1 * attenuation 2 1 1 * corrFactor2 3 2 1 1 1 = 1 :=
  corrFactor2_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
