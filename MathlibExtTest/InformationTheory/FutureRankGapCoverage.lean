/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FutureRankGapCoverage
import Mathlib.Tactic

open Finset InformationTheory

-- Between the first and third of five training observations, the probability
-- of covering BOTH future observations is 1/7 rather than (1/3)².
example : let all := (range (5+2)).powersetCard 2
    let good := all.filter fun S => ∀ x ∈ S,1≤x ∧ x<1+(2-1)+2
    (good.card:ℝ)/all.card=1/7 ∧ (1/3:ℝ)^2<(good.card:ℝ)/all.card := by
  intro all good
  have h := future_rank_gap_coverage 5 2 1 (by decide) (by decide) (by decide)
  have c := h.1 2; change good.card=_ ∧ all.card=_ at c
  rw [c.1,c.2]; norm_num [Nat.choose]
