/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AdjacentSwapCleanRoundSpectrum
import Mathlib.Tactic

/-! # Whole-directory reliability from local swap totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan considers retrieving data at named addresses. Here lookup errors come from parallel exchanges of adjacent directory entries. -/

namespace AdjacentSwapCleanRoundSpectrumTest
open MathlibExt.Combinatorics.AdjacentSwapCleanRoundSpectrum

example : ¬∃ A,feasible 3 4 (fun _ ↦ 2) A ∧ ((Finset.range 3).biUnion A).card=3 := by
  intro h
  have pair := ((spectrum 3 4 3 (fun _ ↦ 2)).mp h).2.2.2 0 (by decide)
  omega

end AdjacentSwapCleanRoundSpectrumTest
