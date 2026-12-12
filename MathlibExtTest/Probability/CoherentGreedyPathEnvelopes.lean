/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoherentGreedyPathEnvelopes
import Mathlib.Tactic

/-! # Coherent perturbations along a conditional-expectation path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, greedy conditional expectations, p. 59. Vadhan chooses the branch with larger conditional mean. The inverse problem with coherent interval-valued payoffs is proved here. -/

namespace CoherentGreedyPathEnvelopesTest
open MathlibExt.Probability.CoherentGreedyPathEnvelopes
example : follows (2,3) [(1,5)] (5/2) := by
  exact ⟨3,2,by norm_num [follows],by norm_num,by norm_num,by norm_num,by norm_num⟩
end CoherentGreedyPathEnvelopesTest
