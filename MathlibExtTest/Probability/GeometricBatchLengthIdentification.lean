/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricBatchLengthIdentification
import Mathlib.Tactic

/-! # Geometric batches of unknown finite-support increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, expected running time and repeated trials, pp. 19–23; §2.3.1, independent samples, p. 24. Vadhan discusses repetition, randomized running times and independent sampling. The compound count observation and simultaneous identification are proved here. -/

open MathlibExt.Probability.GeometricBatchLengthIdentification
namespace GeometricBatchLengthIdentificationTest
-- Unit increments and a half stopping probability give a reading of one third at one half.
example : batch (1/2) Polynomial.X (1/2)=1/3 := by norm_num [batch]
end GeometricBatchLengthIdentificationTest
