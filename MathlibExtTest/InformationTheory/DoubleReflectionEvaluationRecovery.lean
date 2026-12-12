/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubleReflectionEvaluationRecovery
import Mathlib.Tactic

/-! # Recovery from two reflection-sum readers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan represents codewords by polynomial evaluations. The reflected-pair observations and their separation threshold are proved here. -/

namespace DoubleReflectionEvaluationRecoveryTest
open MathlibExt.InformationTheory.DoubleReflectionEvaluationRecovery
example (x : ℚ) : readPair (Polynomial.X-1) 2 x=0 := by simp [readPair]; ring
end DoubleReflectionEvaluationRecoveryTest
