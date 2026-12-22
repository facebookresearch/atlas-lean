/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SevenShoreStarApproximation
import Mathlib.Tactic

/-! # Uniform seven-shore approximation of a weighted cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines cuts through crossing edges. The minimax visible-edge approximation on the seven unoriented nontrivial shores is derived here. -/

namespace SevenShoreStarApproximationTest
open MathlibExt.Combinatorics.SevenShoreStarApproximation

example : shores ![1,2,3,4,5,6] 4=14 := by norm_num [shores]

end SevenShoreStarApproximationTest
