/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.CircularInferencePitchfork
import Mathlib.Tactic.NormNum

/-! # Checks for the circular-inference pitchfork -/

open Domains.Biology.Neuroscience.CircularInferencePitchfork

-- With a nonzero stimulus, ascending feedback changes the input gain.
example : logOddsDrift 1 1 (3 / 4) 2 1 4 1 0 = 10 := by norm_num [logOddsDrift]

-- For rate 3/2 and weight 3/4 the threshold is 2, not the raw switching rate.
example : deriv (drift (3 / 2) (3 / 4) 1) 0 = -(3 / 2) := by
  rw [(hasDerivAt_drift ..).deriv]
  norm_num

example : (∀ x, drift (3 / 2) (3 / 4) 2 x = 0 ↔ x = 0) ∧
    deriv (drift (3 / 2) (3 / 4) 2) 0 = 0 := by
  have h := equilibrium_at_or_below (r := 3 / 2) (w := 3 / 4) (p := 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

-- A positive root above threshold really gives two distinct attracting linearizations.
example : ∃ b : ℝ, 0 < b ∧ drift (3 / 2) (3 / 4) 3 b = 0 ∧
    drift (3 / 2) (3 / 4) 3 (-b) = 0 ∧ deriv (drift (3 / 2) (3 / 4) 3) (-b) < 0 := by
  obtain ⟨_, b, hb, hroots, _, hneg⟩ := equilibria_above (r := 3 / 2) (w := 3 / 4) (p := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨b, hb, (hroots b).mpr (Or.inr (Or.inl rfl)), (hroots (-b)).mpr (Or.inr (Or.inr rfl)), hneg⟩
