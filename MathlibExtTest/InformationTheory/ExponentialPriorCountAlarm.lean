/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialPriorCountAlarm
import Mathlib.Tactic

open InformationTheory

-- For the one-count versus two-count alarms the geometric-ratio cutoff is 1/3.
example (z : ℝ) (hz : z ∈ Set.Ioo 0 1) :
    z*(1-z)^2/(1-z)≤4*z^2*(1-z)^2/(1-z^2) ↔ (1/3:ℝ)≤z := by
  have h := ((exponential_prior_count_alarm 1 (by decide)).2 z hz).2.2.2
  convert h using 1 <;> norm_num [Finset.sum_range_succ]
