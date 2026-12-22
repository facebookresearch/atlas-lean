/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuarterShiftFoldExcessRuler
import Mathlib.Tactic

/-! # Fractional radius in aggregated quadratic folds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups neighboring polynomial evaluations into symbols. Summing normalized median excesses across a shifted integer grid is an additional observation rule. -/

namespace QuarterShiftFoldExcessRulerTest
open MathlibExt.InformationTheory.QuarterShiftFoldExcessRuler

example : sweep 1 (1/4) 0 - sweep 1 (1/4) (1/2) = 1/4 ∧
    sweep 2 (3/4) 0 - sweep 2 (3/4) (1/2) = 1/4 := by norm_num [sweep,Finset.sum_range_succ]

end QuarterShiftFoldExcessRulerTest
