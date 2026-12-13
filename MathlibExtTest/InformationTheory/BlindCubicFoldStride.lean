/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindCubicFoldStride
import Mathlib.Tactic

/-! # Unknown stride in central-product fold readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan records polynomial evaluations. The stride and individual symbols of these real three-site readouts are hidden. -/

namespace BlindCubicFoldStrideTest
open MathlibExt.InformationTheory.BlindCubicFoldStride

example : fold 1 0 0 1 1 2 = fold 1 0 (-2) 1 1 2 ∧
    fold 1 0 0 1 2 2 ≠ fold 1 0 (-2) 1 2 2 := by norm_num [fold]

end BlindCubicFoldStrideTest
