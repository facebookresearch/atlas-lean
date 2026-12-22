/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LabelRunQuotaSubsetSum
import Mathlib.Tactic

/-! # Inferring label-dependent repeat quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan studies independent repetitions. Here only the winning label and a common mean wait are read under a label-dependent consecutive-run rule. -/

namespace LabelRunQuotaSubsetSumTest
open MathlibExt.Probability.LabelRunQuotaSubsetSum

example : raw false (1/6) = raw true (1/2) ∧ raw true (1/6) ≠ raw true (1/2) := by
  norm_num [raw]

end LabelRunQuotaSubsetSumTest
