/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedProposalFirstAccepts
import Mathlib.Tactic

/-! # First accepted labels on a common stream

The real tables and identities are defined and proved here; no probabilistic coupling is
formalized. -/

open MathlibExt.Probability.SharedProposalFirstAccepts
namespace SharedProposalFirstAcceptsTest
-- With equal chances of joint acceptance or double rejection, both singleton labels agree.
example : pair (fun _ _ : Unit ↦ (1/2:ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) (1/2)
    (fun _ ↦ 1) (fun _ ↦ 1) () ()=1 := by norm_num [pair]
end SharedProposalFirstAcceptsTest
