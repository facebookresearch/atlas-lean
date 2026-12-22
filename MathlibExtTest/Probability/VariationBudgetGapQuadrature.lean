/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.VariationBudgetGapQuadrature
import Mathlib.Tactic

/-! # Sampled gaps with one variation budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average. The anchored variation budget and its exact extremal sums are derived here. -/

namespace VariationBudgetGapQuadratureTest
open MathlibExt.Probability.VariationBudgetGapQuadrature
example : travel 2 4 [6,6,6] = 6 := by norm_num [travel]
end VariationBudgetGapQuadratureTest
