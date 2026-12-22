/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenTagResponseBlocks
import Mathlib.Tactic

/-! # Joint hidden tag blocks from separate paired-report surveys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines comparison by event tests. The identification of whole latent response blocks and their multiplicities is local. -/

namespace HiddenTagResponseBlocksTest
open Matrix

-- A nonsingular stochastic factor can be put on either side of a replicate pair.
-- Coincident profiles hide that choice, but splitting the first two classes exposes it.
private def mix : Matrix (Fin 3) (Fin 3) ℚ := !![3/4,1/4,0; 1/4,3/4,0; 0,0,1]

example : mix * diagonal ![1,1,3] = diagonal ![1,1,3] * mix ∧
    (mix * diagonal ![1,2,3] : Matrix (Fin 3) (Fin 3) ℚ) 0 1 ≠
      (diagonal ![1,2,3] * mix : Matrix (Fin 3) (Fin 3) ℚ) 0 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_diagonal,diagonal_mul,mix]
  · norm_num [mul_diagonal,diagonal_mul,mix]

end HiddenTagResponseBlocksTest
