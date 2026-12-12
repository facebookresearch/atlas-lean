/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.QuartetSummaryErrorDecay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open QuartetSummary Finset

-- Only ties at the top share a win. A tie between two losing rivals does not.
example : tieError 2 1 1 = 0 ∧ tieError 2 1 2 = 1/2 ∧ tieError 2 2 2 = 2/3 ∧
    tieError 1 2 2 = 1 := by norm_num [tieError]

-- With no draws all three resolutions tie. With two draws a uniformly chosen maximizer
-- has the same marginal distribution as one draw, for every probability parameter.
example (p : ℝ) : errorProbability 0 p = 2/3 := by
  simp [errorProbability, tieError]

example (p : ℝ) : errorProbability 2 p = 1-p := by
  norm_num [errorProbability, sum_range_succ, Nat.choose, tieError]
  ring

example : Real.log (errorProbability 2 (32/33)) < stirlingLower 2 (32/33) :=
  two_draw_counterexample.2.2.2.2.2.2
