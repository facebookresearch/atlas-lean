/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CompetingSurvivalFollowupHorizons
import Mathlib.Tactic

open InformationTheory Set

-- These two pilot readings cannot pick a single preferred precision-matched follow-up.
example : let I := Icc ((1/100:ℝ)/(1-1/3)) (1/3:ℝ)
    let F := fun (n : ℕ) (d : ℝ) => ((1/100)*(1/3-d)^n+d^2*(1/3+(1/100)/d)^n)/(1/100+d^2)
    let A := fun n d e => F n d-F n e
    (∃ d∈I,∃ e∈I,d<e ∧ A 4 d e<A 3 d e) ∧ (∃ d∈I,∃ e∈I,d<e ∧ A 3 d e<A 4 d e) := by
  intro I F A
  exact (competing_survival_followup_horizons (1/3) (1/100) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2 (by norm_num)
