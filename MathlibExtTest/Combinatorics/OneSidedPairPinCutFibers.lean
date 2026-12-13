/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OneSidedPairPinCutFibers
import Mathlib.Tactic

/-! # Conditional cuts on two banks of vertex pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines a graph cut. The paired pins, four conditional mean cuts and their full price ambiguity are derived here. -/

namespace OneSidedPairPinCutFibersTest
open MathlibExt.Combinatorics.OneSidedPairPinCutFibers

example : pins 12 1 2 3 5 7 11=(22,28,30,-8) := by norm_num [pins]

end OneSidedPairPinCutFibersTest
