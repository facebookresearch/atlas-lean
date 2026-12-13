/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClonedAddressTwoSourceOdds
import Mathlib.Tactic

/-! # Two-source oracle menus with a cloned address

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates oracle averages. The cloned conditional address menu and hidden source are derived here. -/

namespace ClonedAddressTwoSourceOddsTest
open MathlibExt.Probability.ClonedAddressTwoSourceOdds

example : share 2 4 1=share 4 2 1 ∧ share 2 4 1≠share 2 4 2 := by norm_num [share]

end ClonedAddressTwoSourceOddsTest
