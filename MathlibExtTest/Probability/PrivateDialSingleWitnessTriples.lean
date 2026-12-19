/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateDialSingleWitnessTriples
import Mathlib.Tactic

/-! # Private calibration in duplicated-port singleton tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan studies neighbors incident to exactly one edge from a set. The independent gated ports, duplicated labels and private measuring apparatus are derived here. -/

namespace PrivateDialSingleWitnessTriplesTest
open MathlibExt.Probability.PrivateDialSingleWitnessTriples

example : trace (1/4) (1/2) 1 1 0 1=15/32 := by norm_num [trace]

end PrivateDialSingleWitnessTriplesTest
