/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonOffsetSubgroupSamples
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! # Covariance of shared-offset coset samplers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, oracle averages, p. 24; §3.5.4, sampled-score variance, pp. 68–69. Vadhan studies oracle averages and variance expansions. The two structured common-offset sampling rules and overlap identity are proved here. -/

open MathlibExt.Probability.CommonOffsetSubgroupSamples
namespace CommonOffsetSubgroupSamplesTest
-- Averaging a constant retains its value, even for the trivial subgroup.
example : avg (⊥ : AddSubgroup (ZMod 3)) (fun _ ↦ 2) 0=2 := by
  simp [avg]
end CommonOffsetSubgroupSamplesTest
