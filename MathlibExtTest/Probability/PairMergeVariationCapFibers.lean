/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairMergeVariationCapFibers
import Mathlib.Tactic

/-! # Identifying discrepancies from named two-label coarsenings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical difference, p. 169. Vadhan defines statistical difference and describes its half-norm formula. The inverse from variation lost under pair merges is proved here. -/

open MathlibExt.Probability.PairMergeVariationCapFibers
namespace PairMergeVariationCapFibersTest
example : loss 3 5=3 := by norm_num [loss]
end PairMergeVariationCapFibersTest
