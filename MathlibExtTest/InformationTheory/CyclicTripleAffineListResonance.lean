/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicTripleAffineListResonance
import Mathlib.Tactic

/-! # Cyclic reassignment of affine-word endpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses evaluations to encode polynomial messages. Here the three outputs at an interior site have lost their word labels. -/

namespace CyclicTripleAffineListResonanceTest
open MathlibExt.InformationTheory.CyclicTripleAffineListResonance

example : let x : Fin 3 → ℝ := ![0, 2, 5]; let y : Fin 3 → ℝ := ![4, 10, 0]
    value x y 2 0 1 = value x y 2 2 2 ∧ value x y 1 0 1 ≠ value x y 1 2 2 := by
  norm_num [value]

end CyclicTripleAffineListResonanceTest
