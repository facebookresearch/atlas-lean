/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CommunityRecoveryLocalityRingGraphWorstCaseErrorTendstoOne

/-!
# Tests for the converse of the information limit on rings

The limit holds for a sequence alternating between nearest-neighbor rings and complete graphs
at a positive rate, with noise probability one quarter.
-/

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
open scoped NNReal

private noncomputable def noise : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

private def radius (n : ℕ) : ℕ := if Even n then 1 else n

private noncomputable def rate (n : ℕ) : ℝ≥0 :=
  (ringThreshold n noise / (4 * ((ringGraph n (radius n)).edgeFinset.card + 1))).toNNReal

example (ψ : ∀ n : ℕ, ((ringGraph n (radius n)).edgeSet → SampleList Bool) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (radius n)) (rate n) noise) (ψ n))
      atTop (𝓝 1) := by
  have h₀ : 0 < (noise : ℝ) := by norm_num [noise]
  have h₁ : (noise : ℝ) < 1 / 2 := by norm_num [noise]
  refine ringGraph_worstCaseError_tendsto_one h₀ h₁ (show 0 < (1 / 2 : ℝ) by norm_num)
    radius rate ?_ ψ
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hp : 0 < ringThreshold n noise :=
    ringThreshold_pos hn h₀ (by linarith) h₁.ne
  have hd : 0 < (4 : ℝ) * ((ringGraph n (radius n)).edgeFinset.card + 1) := by positivity
  rw [sampleSize, rate, Real.coe_toNNReal _ (div_nonneg hp.le hd.le)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
  have hcard : 0 ≤ ((ringGraph n (radius n)).edgeFinset.card : ℝ) := by positivity
  nlinarith [mul_nonneg hp.le hcard]
