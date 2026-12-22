/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DoubleSuppressedEdgeCoverage
import Mathlib.Tactic

/-! # Coverage losses when two sites are suppressed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, bipartite neighborhood size, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan measures distinct bipartite neighbors. The independent-activation model with two parents per object and its inverse are proved here. -/

namespace DoubleSuppressedEdgeCoverageTest
open MathlibExt.Combinatorics.DoubleSuppressedEdgeCoverage
example : coverage (fun (_ _ : Unit) ↦ (2:ℝ)) (fun _ ↦ 1/2) (fun _ ↦ 1/3) = 4/3 := by
  norm_num [coverage]
end DoubleSuppressedEdgeCoverageTest
