/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BlockCountTieGeometry
import Mathlib.Tactic

/-! # Overlap geometry from ties in sampled block counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.2, set designs, pp. 73–74. Vadhan formulates designs through small block intersections. The tie measurements and their global size ambiguity are derived here. -/

namespace BlockCountTieGeometryTest
open MathlibExt.Combinatorics.BlockCountTieGeometry
example : ties 10 5 3 1=(4,32) ∧ ties 10 6 4 2=(4,32) := by norm_num [ties]
end BlockCountTieGeometryTest
