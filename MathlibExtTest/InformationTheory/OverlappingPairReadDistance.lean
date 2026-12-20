/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OverlappingPairReadDistance
import Mathlib.Tactic

/-! # Errors in overlapping pair reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan measures ordinary coordinate mismatches. The expanded overlapping-pair readout and run-boundary correction are local; received reports here need not be consistent with one underlying word. -/

open MathlibExt.InformationTheory.OverlappingPairReadDistance Finset
namespace OverlappingPairReadDistanceTest
-- Two adjacent changes spoil three pair reports; two separated changes spoil four.
private def x (_ : Fin 5) := false
private def y (i : Fin 5) := decide (i.val < 2)
private def z (i : Fin 5) := decide (i=0 ∨ i=2)
example : hammingDist x y = 2 ∧ hammingDist x z = 2 ∧
    hammingDist (readout (finRotate 5) x) (readout (finRotate 5) y) = 3 ∧
    hammingDist (readout (finRotate 5) x) (readout (finRotate 5) z) = 4 := by decide +kernel
end OverlappingPairReadDistanceTest
