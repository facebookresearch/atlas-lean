/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.AssessmentClubEntry
import Mathlib.Tactic

open MathlibExt.GameTheory.AssessmentClubEntry

example : willing (fun _ : Bool => (1 : ℝ)) (fun _ => 4) 1 10 Finset.univ := by
  norm_num [willing, Finset.sum_const]
