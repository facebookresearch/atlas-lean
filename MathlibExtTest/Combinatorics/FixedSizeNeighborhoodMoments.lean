/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FixedSizeNeighborhoodMoments
import Mathlib.Tactic

/-! # Neighborhood moments of uniform fixed-size inputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan requires expansion for every small source set. These exact averages and deviation counts randomize the left set in a fixed graph; an average is not a worst-case expansion guarantee. -/

open MathlibExt.Combinatorics.FixedSizeNeighborhoodMoments Finset
namespace FixedSizeNeighborhoodMomentsTest
-- Both right vertices have the same singleton neighborhood. Sampling one of two
-- left vertices misses both or neither: the two misses are not independent.
example : missed (fun _ : Bool ↦ {true}) {false}=2 ∧
    missed (fun _ : Bool ↦ {true}) {true}=0 := by decide +kernel
end FixedSizeNeighborhoodMomentsTest
