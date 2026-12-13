/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LeakyUniqueWitnessThreeBanks
import Mathlib.Tactic

/-! # Recovering optional third neighbors from leaky singleton tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan defines a unique neighbor by a single incident edge from an activated set. The leaking two-hit readout and inverse for banked neighborhoods are derived here. -/

namespace LeakyUniqueWitnessThreeBanksTest
open MathlibExt.Combinatorics.LeakyUniqueWitnessThreeBanks

example : readout (1/3) 1 1 (fun _ ↦ 1) 1 1 0=1/3 ∧
    readout (1/3) 1 1 (fun _ ↦ 1) 1 1 1=0 := by norm_num [readout]

end LeakyUniqueWitnessThreeBanksTest
