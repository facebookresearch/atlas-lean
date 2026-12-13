/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.WithdrawalProofRecruitment
import Mathlib.Tactic

open MathlibExt.GameTheory.WithdrawalProofRecruitment

example : lead 1 (fun i => (i : ℝ) - 2) 2 {0, 1}=4 := by norm_num [lead, Finset.sum_insert]
