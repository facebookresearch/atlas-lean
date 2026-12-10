/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.GaussianSignalDetection

/-!
# Tests for Gaussian sensitivity and response bias

## Main results

* `DomainsTest.Biology.GaussianSignalDetection.positiveSensitivity` checks interior rate
  formulas, recovery, the logarithmic density ratio, and the slope-one relation at `d = 2`, `k = 3`.
* `DomainsTest.Biology.GaussianSignalDetection.quartileRecovery` constructs the unique
  parameters for hit rate `3 / 4` and false-alarm rate `1 / 4` in normal-score coordinates.
* `DomainsTest.Biology.GaussianSignalDetection.criterionMovement` checks unchanged
  sensitivity and distinct criterion locations at criteria `1` and `3`.
* `DomainsTest.Biology.GaussianSignalDetection.negativeSensitivity` checks recovery and
  the density-ratio identities at `d = -2`, `k = 1`.
* `DomainsTest.Biology.GaussianSignalDetection.zeroSensitivity` checks coincident rates
  and unit likelihood ratio at `d = 0`, `k = 2`.
-/

@[expose] public section

namespace DomainsTest.Biology.GaussianSignalDetection

open WantedExt.Biology.GaussianSignalDetectionWanted
open WantedExt.Biology.LinearZROCWanted (falseAlarmRate hitRate normalScore)

theorem positiveSensitivity :
    hitRate 2 1 3 = BerryEsseenModel.normalCDF (-1) ∧
    falseAlarmRate 3 = BerryEsseenModel.normalCDF (-3) ∧
    hitRate 2 1 3 ∈ Set.Ioo 0 1 ∧ falseAlarmRate 3 ∈ Set.Ioo 0 1 ∧
    normalScore (hitRate 2 1 3) - normalScore (falseAlarmRate 3) = 2 ∧
    -(normalScore (hitRate 2 1 3) + normalScore (falseAlarmRate 3)) / 2 = 2 ∧
    0 < likelihoodRatio 2 3 ∧ Real.log (likelihoodRatio 2 3) = 4 ∧
    Real.log (likelihoodRatio 2 3) =
      (normalScore (falseAlarmRate 3) ^ 2 - normalScore (hitRate 2 1 3) ^ 2) / 2 ∧
    normalScore (hitRate 2 1 3) = normalScore (falseAlarmRate 3) + 2 := by
  obtain ⟨hH, hF, hHi, hFi, hd, hc, hβ, hlog, hsq, hline⟩ :=
    sensitivity_responseBias.1 2 3
  refine ⟨?_, hF, hHi, hFi, hd.symm, ?_, hβ, ?_, hsq, hline⟩
  · norm_num at hH
    exact hH
  · norm_num [criterionLocation] at hc
    simpa using hc.symm
  · norm_num [criterionLocation] at hlog
    exact hlog

theorem quartileRecovery :
    let d := normalScore (3 / 4) - normalScore (1 / 4)
    let k := -normalScore (1 / 4)
    hitRate d 1 k = 3 / 4 ∧ falseAlarmRate k = 1 / 4 ∧
    ∀ d' k' : ℝ, hitRate d' 1 k' = 3 / 4 → falseAlarmRate k' = 1 / 4 →
      d' = d ∧ k' = k := by
  obtain ⟨p, hp, hu⟩ := sensitivity_responseBias.2.1 (3 / 4) (1 / 4)
    (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, hd, hc, _⟩ := sensitivity_responseBias.1 p.1 p.2
  rw [hp.1, hp.2] at hd hc
  have hk : p.2 = -normalScore (1 / 4) := by
    unfold criterionLocation at hc
    linarith
  have he : p = (normalScore (3 / 4) - normalScore (1 / 4), -normalScore (1 / 4)) :=
    Prod.ext hd hk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hd, hk] using hp.1
  · simpa only [hk] using hp.2
  · intro d' k' hH hF
    have h := (hu (d', k') ⟨hH, hF⟩).trans he
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem criterionMovement :
    normalScore (hitRate 2 1 1) - normalScore (falseAlarmRate 1) =
      normalScore (hitRate 2 1 3) - normalScore (falseAlarmRate 3) ∧
    criterionLocation 2 3 - criterionLocation 2 1 = 2 ∧
    criterionLocation 2 1 ≠ criterionLocation 2 3 := by
  have h := sensitivity_responseBias.2.2 2 1 3
  refine ⟨h.1, ?_, ?_⟩
  · convert h.2.1 using 1
    norm_num
  · intro hc
    have he := h.2.2.mp hc
    norm_num at he

theorem negativeSensitivity :
    normalScore (hitRate (-2) 1 1) - normalScore (falseAlarmRate 1) = -2 ∧
    0 < likelihoodRatio (-2) 1 ∧ Real.log (likelihoodRatio (-2) 1) = -4 ∧
    Real.log (likelihoodRatio (-2) 1) =
      (normalScore (falseAlarmRate 1) ^ 2 - normalScore (hitRate (-2) 1 1) ^ 2) / 2 ∧
    normalScore (hitRate (-2) 1 1) = normalScore (falseAlarmRate 1) - 2 := by
  obtain ⟨_, _, _, _, hd, _, hβ, hlog, hsq, hline⟩ :=
    sensitivity_responseBias.1 (-2) 1
  refine ⟨hd.symm, hβ, ?_, hsq, ?_⟩
  · norm_num [criterionLocation] at hlog
    exact hlog
  · simpa only [sub_eq_add_neg] using hline

theorem zeroSensitivity :
    hitRate 0 1 2 = falseAlarmRate 2 ∧ likelihoodRatio 0 2 = 1 ∧
    Real.log (likelihoodRatio 0 2) = 0 := by
  obtain ⟨hH, hF, _, _, _, _, _, hlog, _⟩ := sensitivity_responseBias.1 0 2
  refine ⟨?_, ?_, ?_⟩
  · simp only [zero_sub] at hH
    exact hH.trans hF.symm
  · simp [likelihoodRatio,
      ne_of_gt (ProbabilityTheory.gaussianPDFReal_pos 0 1 2 one_ne_zero)]
  · simpa using hlog

end DomainsTest.Biology.GaussianSignalDetection
