/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalWitnessSwapTomography
import Mathlib.Tactic

/-! # First-witness sensitivity to adjacent priority swaps

Source: Salil P. Vadhan, [*Pseudorandomness*](
https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.3.3, first satisfied clauses in approximate counting, pp.
29–30. Vadhan uses a canonical first satisfied clause. This test checks the swap reading on two
labels; the inverse is proved in the imported module. -/

open MathlibExt.Combinatorics.CanonicalWitnessSwapTomography
namespace CanonicalWitnessSwapTomographyTest
example : flip (fun _ : Finset (Fin 2) ↦ (1:ℝ)) {0,1} 0 1=1 := by
  unfold MathlibExt.Combinatorics.CanonicalWitnessSwapTomography.flip
  rw [show ({0,1} : Finset (Fin 2)).powerset = {∅,{0},{1},{0,1}} by decide]
  norm_num
  decide
end CanonicalWitnessSwapTomographyTest
