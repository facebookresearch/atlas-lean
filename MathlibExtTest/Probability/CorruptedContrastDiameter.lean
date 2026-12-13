/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorruptedContrastDiameter
import Mathlib.Tactic

/-! # Uncertainty of a signed contrast under faulty probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3, Computational Problem 2.23, p. 24. Vadhan asks for uniform oracle-average estimation. The signed contrast, metric constraint and two possible fault patterns considered here are local. -/

namespace CorruptedContrastDiameterTest
open MathlibExt.Probability.CorruptedContrastDiameter

example : roof 10 (fun _ : Unit ↦ (3 : ℝ)) (fun _ ↦ 1) [()] 7 = 5 := by
  norm_num [roof, Real.dist_eq]

end CorruptedContrastDiameterTest
