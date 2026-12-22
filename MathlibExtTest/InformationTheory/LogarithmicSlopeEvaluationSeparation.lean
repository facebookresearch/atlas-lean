/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LogarithmicSlopeEvaluationSeparation
import Mathlib.Tactic

/-! # Scale-invariant polynomial slope readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, univariate root bound, pp. 13–14; §5.1.3, finite evaluation words, pp. 139–140. Vadhan bounds agreements of ordinary polynomial evaluations by roots. The derivative-based readout and its global scalar ambiguity are proved here. -/

open MathlibExt.InformationTheory.LogarithmicSlopeEvaluationSeparation
namespace LogarithmicSlopeEvaluationSeparationTest
-- At zero the word for X reports a root marker, while the word for one reports slope zero.
example : readout (Polynomial.X : Polynomial ℚ) 0=none ∧ readout (1 : Polynomial ℚ) 0=some 0 := by
  simp [readout]
end LogarithmicSlopeEvaluationSeparationTest
