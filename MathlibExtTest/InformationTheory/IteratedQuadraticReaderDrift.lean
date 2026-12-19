/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IteratedQuadraticReaderDrift
import Mathlib.Tactic

/-! # Quadratic self-evaluation with shared drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan gives an evaluation encoding for polynomials. The blind iterated reader and its calibration are proved here. -/

namespace IteratedQuadraticReaderDriftTest
open MathlibExt.InformationTheory.IteratedQuadraticReaderDrift

example : report 1 0 1 2 (fun _ ↦ -3) 1 3 = 49 := by norm_num [report]

end IteratedQuadraticReaderDriftTest
