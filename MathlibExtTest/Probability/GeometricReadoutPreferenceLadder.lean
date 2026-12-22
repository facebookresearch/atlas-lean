/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricReadoutPreferenceLadder
import Mathlib.Tactic

/-! # Repeated preference changes under geometric sampling

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.3, Computational Problem 2.23, p.
24. Vadhan asks for a uniform average from oracle access. The geometric read and the change of
ordering for equally balanced tapes are local. -/

namespace GeometricReadoutPreferenceLadderTest
open MathlibExt.Probability.GeometricReadoutPreferenceLadder

example : readout (1 / 2) [false, true, true] = 3 / 4 := by
  norm_num [readout]

end GeometricReadoutPreferenceLadderTest
