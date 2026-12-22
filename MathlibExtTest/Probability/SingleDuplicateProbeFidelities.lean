/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleDuplicateProbeFidelities
import Mathlib.Tactic

/-! # Noisy probes with a hidden repeated draw

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Algorithm 2.24, p. 24. Vadhan estimates a population mean from oracle queries. The repeated-draw channel and identifiability statement are derived here. -/

namespace SingleDuplicateProbeFidelitiesTest
open MathlibExt.Probability.SingleDuplicateProbeFidelities

example : pair (1/2) (3/4) (2/3) (1/3) = 1/4 := by norm_num [pair]

end SingleDuplicateProbeFidelitiesTest
