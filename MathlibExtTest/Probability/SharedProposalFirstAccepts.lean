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

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §1.3, finite probability; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan uses a finite proposal population and a membership test for approximate counting. The coupled first-accept experiment is different; its joint law is proved here. -/

open MathlibExt.Probability.SharedProposalFirstAccepts
namespace SharedProposalFirstAcceptsTest
-- With equal chances of joint acceptance or double rejection, both singleton labels agree.
example : pair (fun _ _ : Unit ↦ (1/2:ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) (1/2)
    (fun _ ↦ 1) (fun _ ↦ 1) () ()=1 := by norm_num [pair]
end SharedProposalFirstAcceptsTest
