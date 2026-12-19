/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenSeedResponseMoments
import Mathlib.Tactic

/-! # Identification from hidden-seed reuse

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines extraction with a fresh independent seed, including a public-seed notion. The seed is hidden and held fixed here; finite moment identification is derived separately. -/

open MathlibExt.Probability.HiddenSeedResponseMoments Finset
namespace HiddenSeedResponseMomentsTest
-- Reusing a hidden fair choice between biases zero and one gives a fair single bit
-- but all subsequent bits are identical. The all-ones pair has mass one half, not one quarter.
private def p (i : Bool) : ℝ := if i then 1 else 0
example : prob p (fun _ ↦ 1/2) 1 0=1/2 ∧ prob p (fun _ ↦ 1/2) 2 0=1/2 := by
  norm_num [prob,p,Fintype.sum_bool]
end HiddenSeedResponseMomentsTest
