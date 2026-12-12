/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.WolbachiaOptimalRelease

/-! Tests for the Wolbachia release model: a parameter set satisfying the source's condition
(6), the value of its invasion threshold, the bistability of the frequency drift around that
threshold, and the positivity of the release gain. -/

open Set

namespace DomainsTest.Biology.Ecology.WolbachiaOptimalRelease

open Domains.Biology.Ecology.WolbachiaOptimalRelease

/-- The source's biologically motivated values: a slight fecundity reduction
`b₂⁰/b₁⁰ = 9/10`, a slight life-span reduction `d₂/d₁ = 11/10`, almost complete cytoplasmic
incompatibility `s_h = 9/10`, and carrying capacity `K = 1`. Then
`d₁ b₂⁰ / (d₂ b₁⁰) = 9/11`. -/
noncomputable def testParams : Parameters where
  b₁ := 10
  b₂ := 9
  d₁ := 10
  d₂ := 11
  sh := 9 / 10
  K := 1

/-- The test parameters satisfy the source's standing assumptions, including condition (6)
`1 - s_h < d₁ b₂⁰ / (d₂ b₁⁰) < 1`, here `1/10 < 9/11 < 1`. -/
theorem hypotheses_testParams : Hypotheses testParams := by
  refine ⟨by norm_num [testParams], by norm_num [testParams], by norm_num [testParams],
    by norm_num [testParams], ⟨by norm_num [testParams], by norm_num [testParams]⟩,
    by norm_num [testParams], by norm_num [testParams], by norm_num [testParams]⟩

/-- The invasion threshold of the test parameters is `(10/9)(1 - 9/11) = 20/99`. -/
theorem invasionThreshold_testParams : testParams.invasionThreshold = 20 / 99 := by
  norm_num [Parameters.invasionThreshold, testParams]

/-- The threshold lies strictly between `0` and `1`. -/
theorem invasionThreshold_mem_testParams : testParams.invasionThreshold ∈ Ioo (0 : ℝ) 1 :=
  hypotheses_testParams.invasionThreshold_mem_Ioo

/-- The drift vanishes at the threshold. -/
theorem freqDrift_threshold_testParams : testParams.freqDrift (20 / 99) = 0 := by
  have h := hypotheses_testParams.freqDrift_threshold
  rwa [invasionThreshold_testParams] at h

/-- Below the threshold the infection decays: `f(1/10) < 0`. -/
theorem freqDrift_tenth_neg : testParams.freqDrift (1 / 10) < 0 := by
  refine hypotheses_testParams.freqDrift_neg_of_lt_threshold (by norm_num) ?_
  rw [invasionThreshold_testParams]; norm_num

/-- Above the threshold it spreads: `f(1/2) > 0`. -/
theorem freqDrift_half_pos : 0 < testParams.freqDrift (1 / 2) := by
  refine hypotheses_testParams.freqDrift_pos_of_threshold_lt ?_ (by norm_num)
  rw [invasionThreshold_testParams]; norm_num

/-- Releases always raise the frequency: `g(1/2) > 0`. -/
theorem releaseGain_half_pos : 0 < testParams.releaseGain (1 / 2) :=
  hypotheses_testParams.releaseGain_pos (by norm_num) (by norm_num)

end DomainsTest.Biology.Ecology.WolbachiaOptimalRelease
