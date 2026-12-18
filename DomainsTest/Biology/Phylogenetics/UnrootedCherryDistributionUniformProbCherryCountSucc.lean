/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedCherryDistributionUniformProbCherryCountSucc
import Mathlib.Tactic.NormNum

/-! # Tests for the PDA cherry recursion -/

open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

-- Both ways to reach three cherries contribute in the step from six to seven taxa.
example :
    uniformProb 7 (· = 3) = uniformProb 6 (· = 3) + (2 / 9 : ℝ) * uniformProb 6 (· = 2) := by
  have h := uniformProb_cherryCount_succ 6 3 (by decide) (by decide) (by decide)
  norm_num at h
  exact h

-- At the lower endpoint, the recursion still accepts the predecessor event at one cherry.
example :
    uniformProb 6 (· = 2) =
      (6 / 7 : ℝ) * uniformProb 5 (· = 2) + (3 / 7 : ℝ) * uniformProb 5 (· = 1) := by
  have h := uniformProb_cherryCount_succ 5 2 (by decide) (by decide) (by decide)
  norm_num at h
  exact h

-- The statement also covers indices above the support, where a coefficient can be negative.
example :
    uniformProb 9 (· = 6) =
      (17 / 13 : ℝ) * uniformProb 8 (· = 6) - (2 / 13 : ℝ) * uniformProb 8 (· = 5) := by
  have h := uniformProb_cherryCount_succ 8 6 (by decide) (by decide) (by decide)
  norm_num at h
  simpa only [sub_eq_add_neg, neg_mul, neg_div] using h
