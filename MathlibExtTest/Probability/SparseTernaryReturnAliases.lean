/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SparseTernaryReturnAliases
import Mathlib.Tactic

/-! # Sparse return observations on a ternary ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes walk transitions. The return-only alias classification and its interior admissibility criterion are derived here. -/

namespace SparseTernaryReturnAliasesTest
open MathlibExt.Probability.SparseTernaryReturnAliases

example : returns (1/2) (1/3) (1/6) = returns (1/6) (1/3) (1/2) := by norm_num [returns]

end SparseTernaryReturnAliasesTest
