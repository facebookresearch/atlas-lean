/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindCubicIncrementStrides
import Mathlib.Tactic

/-! # Blind strides of cubic increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by point values. The two unknown shifts and six increment readings are the model proved here. -/

namespace BlindCubicIncrementStridesTest
open MathlibExt.InformationTheory.BlindCubicIncrementStrides

example : readout 1 0 0 2 = (8,26,2) := by norm_num [readout]

end BlindCubicIncrementStridesTest
