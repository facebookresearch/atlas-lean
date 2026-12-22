/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WeightedShiftMomentDegree
import Mathlib.Tactic

/-! # Moment cancellation in shifted evaluation sums

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes messages by polynomial evaluations. The weighted translated readout and its exact degree and kernel are proved here. -/

namespace WeightedShiftMomentDegreeTest
open MathlibExt.InformationTheory.WeightedShiftMomentDegree
example : stencil (fun i : Bool ↦ if i then (1:ℚ) else -1) (fun i ↦ if i then 1 else 0)
    (Polynomial.X^2)=2*Polynomial.X+1 := by
  simp [stencil,Polynomial.pow_comp]; ring
end WeightedShiftMomentDegreeTest
