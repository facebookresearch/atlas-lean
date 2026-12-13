/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubleAgeExcursionOdds
import Mathlib.Tactic

/-! # Doubly aged excursion cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes finite walks using transitions. The unknown survival conditioning ages and recovery from two selected cohorts are derived here. -/

namespace DoubleAgeExcursionOddsTest
open MathlibExt.Probability.DoubleAgeExcursionOdds

example : tail (1/4) (1/2) 1 1 1 = 5/12 := by norm_num [tail]

end DoubleAgeExcursionOddsTest
