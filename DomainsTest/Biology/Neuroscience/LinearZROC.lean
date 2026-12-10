/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.LinearZROC

/-! # Checks for the linear zROC of the Gaussian recognition-memory model -/

namespace DomainsTest.Biology.LinearZROC

open WantedExt.Biology.LinearZROCWanted

private theorem hσ : (0 : ℝ) < 2 := by norm_num

-- The zROC equation at μ = 1, σ = 2 holds for every criterion.
example (c : ℝ) :
    normalScore (hitRate 1 2 c) = 1 / 2 + normalScore (falseAlarmRate c) / 2 := by
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := (linear_zROC 1 2 hσ).1 c
  exact h8

-- At criterion c = 0, the normal scores are x = 0 and y = 1 / 2.
example : normalScore (falseAlarmRate 0) = 0 ∧ normalScore (hitRate 1 2 0) = 1 / 2 := by
  obtain ⟨_, _, _, _, _, h6, h7, _⟩ := (linear_zROC 1 2 hσ).1 0
  constructor
  · rw [h6]
    norm_num
  · rw [h7]
    norm_num

-- Both rates at c = 0 lie strictly between zero and one.
example : falseAlarmRate 0 ∈ Set.Ioo 0 1 ∧ hitRate 1 2 0 ∈ Set.Ioo 0 1 := by
  obtain ⟨_, _, _, h4, h5, _, _, _⟩ := (linear_zROC 1 2 hσ).1 0
  exact ⟨h4, h5⟩

-- The rates at c = 0 agree with the normal CDF.
example : falseAlarmRate 0 = BerryEsseenModel.normalCDF (-0) ∧
    hitRate 1 2 0 = BerryEsseenModel.normalCDF ((1 - 0) / 2) := by
  obtain ⟨_, h2, h3, _, _, _, _, _⟩ := (linear_zROC 1 2 hσ).1 0
  exact ⟨h2, h3⟩

-- Corollary: the false-alarm rate and the normal CDF sum to one.
example (c : ℝ) : falseAlarmRate c + BerryEsseenModel.normalCDF c = 1 := by
  have h1 := ((linear_zROC 1 2 hσ).1 c).1
  linarith

-- The criterion-to-zFA map is bijective.
example : Function.Bijective (fun c : ℝ => normalScore (falseAlarmRate c)) :=
  (linear_zROC 1 2 hσ).2.1

-- The line characterization at the point (x, y) = (0, 1 / 2).
example : (1 / 2 : ℝ) = 1 / 2 + 0 / 2 ↔
    ∃! c : ℝ, normalScore (falseAlarmRate c) = 0 ∧
      normalScore (hitRate 1 2 c) = 1 / 2 :=
  (linear_zROC 1 2 hσ).2.2 0 (1 / 2)

-- The point (0, 1 / 2) is attained, uniquely at c = 0.
example : ∃! c : ℝ, normalScore (falseAlarmRate c) = 0 ∧
    normalScore (hitRate 1 2 c) = 1 / 2 :=
  ((linear_zROC 1 2 hσ).2.2 0 (1 / 2)).mp (by norm_num)

end DomainsTest.Biology.LinearZROC
