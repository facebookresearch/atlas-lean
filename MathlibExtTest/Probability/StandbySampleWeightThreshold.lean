/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StandbySampleWeightThreshold
import Mathlib.Tactic

/-! # Optimal averaging with one adverse sample substitution

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates the mean of an oracle by averaging. The heterogeneous single-substitution design and its exact equality statement are derived here. -/

namespace StandbySampleWeightThresholdTest
open MathlibExt.Probability.StandbySampleWeightThreshold

example : risk (fun _ : Bool ↦ 1) (fun _ ↦ 2) (fun i ↦ if i then 1/4 else 3/4) true=7/8 := by
  norm_num [risk,Fintype.sum_bool]

end StandbySampleWeightThresholdTest
