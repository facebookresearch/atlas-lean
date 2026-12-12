/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TelegraphSegmentedElongation
import Mathlib.Tactic.NormNum

/-! # Checks on a two-segment gene with premature detachment -/

open TelegraphElongation

private def rates : Rates where
  su := 1
  sb := 1
  r := 4
  k := 2
  d := 2
  dm := 1
  su_pos := by norm_num
  sb_nonneg := by norm_num
  r_nonneg := by norm_num
  k_pos := by norm_num
  d_nonneg := by norm_num
  dm_pos := by norm_num

example : rates.profile 2 1 = 1 / 2 ∧ rates.profile 2 2 = 1 / 4 ∧
    rates.profile 2 3 = 1 / 2 := by norm_num [Rates.profile, rates]

example : rates.covProfile 2 0 0 = 1 / 4 ∧ rates.covProfile 2 0 1 = 1 / 6 ∧
    rates.covProfile 2 0 3 = 1 / 27 := by
  obtain ⟨h, hm⟩ := rates.promoter_weights 2
  simp only [Rates.covProfile, Rates.extra, h 0 (by decide), h 1 (by decide), hm]
  norm_num [Rates.shot, Rates.profile, rates]

example : rates.jumpNoise 2 0 1 = 0 ∧ rates.jumpNoise 2 1 2 = -1 ∧
    rates.jumpNoise 2 2 3 = -(1 / 2) := by
  norm_num [Rates.jumpNoise, Rates.noiseAt, Rates.shot, Rates.profile, Rates.gain, Rates.loss,
    rates]
