/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationSFSHittingTimeSubLogTendsto

import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! Tests of the hitting-time asymptotics for binary and ternary splitting. -/

open Filter Topology Real MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

/-- Deterministic splitting into `n` offspring has mean `n`. -/
lemma offspringMean_pure (n : ℕ) : offspringMean (PMF.pure n) = n := by
  rw [offspringMean, tsum_eq_single n (fun k hk ↦ by simp [PMF.pure_apply, hk])]
  simp [PMF.pure_apply]

/-- Deterministic splitting has a finite third moment. -/
lemma summable_cube_pure (n : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * ((PMF.pure n) k).toReal :=
  (hasSum_single n fun k hk ↦ by simp [PMF.pure_apply, hk]).summable

/-- Binary splitting at rate `1` (the Yule process, `λ = 1`): `τ_N - ln (N / Y) → 0` on
survival. -/
example :
    ∀ᵐ ω ∂noiseLaw (PMF.pure 2), Survives 1 ω →
      Tendsto (fun N : ℕ ↦ hittingTime 1 ω N - log (N / martingaleLimit 1 (PMF.pure 2) ω))
        atTop (𝓝 0) := by
  have hr : growthRate 1 (PMF.pure 2) = 1 := by norm_num [growthRate, offspringMean_pure]
  simpa only [hr, div_one] using
    hittingTime_sub_log_tendsto one_pos (by norm_num [offspringMean_pure])
      (summable_cube_pure 2)

/-- Ternary splitting at rate `2` (`λ = 4`): `τ_N - ln (N / Y) / 4 → 0` on survival. -/
example :
    ∀ᵐ ω ∂noiseLaw (PMF.pure 3), Survives 2 ω →
      Tendsto (fun N : ℕ ↦ hittingTime 2 ω N - log (N / martingaleLimit 2 (PMF.pure 3) ω) / 4)
        atTop (𝓝 0) := by
  have hr : growthRate 2 (PMF.pure 3) = 4 := by norm_num [growthRate, offspringMean_pure]
  simpa only [hr] using
    hittingTime_sub_log_tendsto (a := 2) (u := PMF.pure 3) (by norm_num)
      (by norm_num [offspringMean_pure]) (summable_cube_pure 3)

/-- A consequence: on survival the hitting times of binary splitting at rate `1` differ by
`ln 2 + o(1)` when the target size doubles. -/
example :
    ∀ᵐ ω ∂noiseLaw (PMF.pure 2), Survives 1 ω → 0 < martingaleLimit 1 (PMF.pure 2) ω →
      Tendsto (fun N : ℕ ↦ hittingTime 1 ω (2 * N) - hittingTime 1 ω N) atTop (𝓝 (log 2)) := by
  have hr : growthRate 1 (PMF.pure 2) = 1 := by norm_num [growthRate, offspringMean_pure]
  filter_upwards [hittingTime_sub_log_tendsto one_pos (by norm_num [offspringMean_pure])
    (summable_cube_pure 2)] with ω hω hs hY
  have h := hω hs
  simp only [hr, div_one] at h
  have h2 : Tendsto (fun N : ℕ ↦ hittingTime 1 ω (2 * N) -
      log ((2 * N : ℕ) / martingaleLimit 1 (PMF.pure 2) ω)) atTop (𝓝 0) :=
    h.comp (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id)
  have hsum := (h2.sub h).add (tendsto_const_nhds (x := log 2))
  rw [sub_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, log_mul (by norm_num) (div_pos hN' hY).ne']
  ring
