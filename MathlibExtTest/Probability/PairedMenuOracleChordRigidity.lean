/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedMenuOracleChordRigidity
import Mathlib.Tactic

/-! # Weighted two-address oracle panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a mean through queries. These restricted conditional means and variances instead infer unknown scores and access weights. -/

namespace PairedMenuOracleChordRigidityTest
open MathlibExt.Probability.PairedMenuOracleChordRigidity

example : panel 1 4 2 1 = panel 4 1 1 2 := by norm_num [panel]

end PairedMenuOracleChordRigidityTest
