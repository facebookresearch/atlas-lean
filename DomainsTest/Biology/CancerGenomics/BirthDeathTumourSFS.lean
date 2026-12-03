/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourSFS

/-! Tests for the expected site frequency spectrum and mutational burden of a birth–death tumour:
the expected size `N(t)` as the mean of the transition law at `b = 2`, `d = 1`, `t = ln 2`; the
balanced burden integral at `b t = 1` (`2 m N₀ ln 2`), its conditioned value for one cell at
`b = d = 1`, `t = 1` (`4 m ln 2`, survival probability `1/2`), the same value as Eq. (21) with
`N_f = Ñ(1) = 2`, and the sum of Theorem 1 over
`k ≥ 1`; the burden of five preexisting mutations, each in one of two founders (`10/3`); the
unequal-rate burden integral at `b = 2`, `d = 1`, `t = ln 2` (`8 m ln(3/2)`); and the convention
`N₀ = 0`. -/

public section

open Real Filter Topology MathlibExt.Probability.LinearBirthDeath
  Domains.Biology.CancerGenomics.BirthDeathTumourSFS

namespace DomainsTest.Biology.CancerGenomics.BirthDeathTumourSFS

theorem growth_exp : exp ((2 - 1) * log 2) = 2 := by
  rw [show ((2 : ℝ) - 1) * log 2 = log 2 by ring, exp_log (by norm_num)]

-- Three cells at `b = 2`, `d = 1`, `t = ln 2`: `N(t) = 3 · 2 = 6` is the mean size.
example : expectedSize 3 2 1 (log 2) = 6 ∧
    HasSum (fun y : ℕ ↦ (y : ℝ) * transitionProb 2 1 (log 2) 3 y) 6 := by
  have h6 : expectedSize 3 2 1 (log 2) = 6 := by
    rw [expectedSize, growth_exp]
    norm_num
  exact ⟨h6, h6 ▸ hasSum_mul_transitionProb_expectedSize (by norm_num) (by norm_num)
    (log_nonneg (by norm_num)) 3⟩

/-! ### The burden of new mutations -/

-- Balanced rates at `b t = 1` (`b = 2`, `t = 1/2`): the burden integral is `2 m N₀ ln 2`.
example (m : ℝ) (N₀ : ℕ) :
    ∫ s in (0 : ℝ)..(1 / 2), 2 * m * 2 * expectedSize N₀ 2 2 s *
      (1 - transitionProb 2 2 (1 / 2 - s) 1 0) = 2 * m * N₀ * log 2 := by
  rw [integral_burden_balanced m (by norm_num) (by norm_num)]
  norm_num

-- One cell at `b = d = 1`, `t = 1`: conditioning on survival (probability `1/2`) doubles the
-- burden, `burdenNew = 2 · 2 m ln 2`.
theorem burdenNew_balanced_one (m : ℝ) : burdenNew m 1 1 1 1 = 4 * m * log 2 := by
  rw [burdenNew_balanced m (by norm_num) (by norm_num)]
  norm_num
  ring

-- Eq. (21) with `N_f = Ñ(t)`: here `Ñ(1) = 1 / (1 - 1/2) = 2`, so the burden is `2 m · 2 · ln 2`.
example (m : ℝ) : conditionedSize 1 1 1 1 = 2 ∧ burdenNew m 1 1 1 1 = 2 * m * 2 * log 2 := by
  have hc : conditionedSize 1 1 1 1 = 2 := by
    rw [conditionedSize, expectedSize, transitionProb_zero_right]
    norm_num [extinctionProb]
  refine ⟨hc, ?_⟩
  rw [burdenNew_balanced_eq_conditionedSize m (by norm_num) (by norm_num), hc]
  norm_num

-- Summing Theorem 1 over `k ≥ 1` gives Theorem 2: here `∑_{k ≥ 1} sfsNew = 4 m ln 2`.
example (m : ℝ) : HasSum (fun k : ℕ ↦ sfsNew m 1 1 1 1 (k + 1)) (4 * m * log 2) :=
  burdenNew_balanced_one m ▸ hasSum_sfsNew (by norm_num) (by norm_num) (by norm_num) m 1

-- The conditioned burden per cell tends to `2 m ln(1 + b t)`, here `2 m ln 2`.
example (m : ℝ) :
    Tendsto (fun N₀ : ℕ ↦ burdenNew m 1 1 N₀ 1 / N₀) atTop (𝓝 (2 * m * log 2)) := by
  convert tendsto_burdenNew_balanced_div (b := 1) (t := 1) m (by norm_num) (by norm_num) using 4
  norm_num

-- Preexisting mutations: five mutations, each carried by one of the two founders, at
-- `b = d = 1`, `t = 1`: `burdenPre = (1 - 1/4)⁻¹ · 5 (1 - 1/2) = 10/3`, the sum of the spectrum.
example : HasSum (fun k : ℕ ↦ sfsPre 1 1 2 1 (fun k' ↦ if k' = 1 then 5 else 0) (k + 1))
    (10 / 3) := by
  have h := hasSum_sfsPre (b := 1) (d := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num) 2
    (fun k' ↦ if k' = 1 then 5 else 0)
  have hα : transitionProb 1 1 1 1 0 = 1 / 2 :=
    (transitionProb_one_succ_balanced 1 1 (by norm_num) 0).1.trans (by norm_num)
  have hv : burdenPre 1 1 2 1 (fun k' ↦ if k' = 1 then 5 else 0) = 10 / 3 := by
    rw [burdenPre, show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num),
      transitionProb_zero_right, ← transitionProb_one_zero, hα]
    norm_num
  rwa [hv] at h

-- Unequal rates at `b = 2`, `d = 1`, `t = ln 2` from one cell:
-- `2 m (b / d) N(t) ln(b / (b - d) - e^{-(b-d)t} d / (b - d)) = 8 m ln(3/2)`.
example (m : ℝ) :
    ∫ s in (0 : ℝ)..log 2, 2 * m * 2 * expectedSize 1 2 1 s *
      (1 - transitionProb 2 1 (log 2 - s) 1 0) = 8 * m * log (3 / 2) := by
  rw [integral_burden_of_ne m (by norm_num) (by norm_num) (by norm_num)
    (log_nonneg (by norm_num)), expectedSize, growth_exp,
    show -((2 - 1) * log 2) = -log 2 by ring, exp_neg, exp_log (by norm_num)]
  norm_num
  ring

-- Convention: with no cells (`N₀ = 0`) the conditioning factor `1 / (1 - 1)` is `0`.
example (m b d t : ℝ) : burdenNew m b d 0 t = 0 := by
  simp [burdenNew, transitionProb_zero_right]

end DomainsTest.Biology.CancerGenomics.BirthDeathTumourSFS
