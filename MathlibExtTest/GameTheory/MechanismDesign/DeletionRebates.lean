/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DeletionRebates
import Mathlib.Tactic

open MathlibExt.GameTheory.DeletionRebates

private theorem ordered : ([9, 5, 2] : List ℝ).Pairwise (· ≥ ·) := by norm_num [List.pairwise_cons]
example : rebate [9, 5, 2] 0 = 2 / 3 := by
  simpa using (accounting 9 5 2 [] ordered (by norm_num)).1 0
example : rebate [9, 5, 2] 2 = 5 / 3 := by
  simpa using (accounting 9 5 2 [] ordered (by norm_num)).1 2
