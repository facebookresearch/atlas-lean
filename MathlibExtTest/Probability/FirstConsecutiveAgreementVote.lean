/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstConsecutiveAgreementVote
import Mathlib.Tactic

/-! # Stopping a vote on the first adjacent agreement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Proposition 2.22, pp. 22–23. Vadhan analyzes majority amplification by independent repetitions. The adjacent-agreement stopping rule and its exact read and success laws are proved here. -/

open MathlibExt.Probability.FirstConsecutiveAgreementVote
namespace FirstConsecutiveAgreementVoteTest
-- A fair first bit leaves one eighth of the mass unresolved ending in each value after one block.
example : live (1/2) 1=(1/8,1/8) := by norm_num [live]
end FirstConsecutiveAgreementVoteTest
