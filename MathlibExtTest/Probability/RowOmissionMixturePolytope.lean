/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RowOmissionMixturePolytope
import Mathlib.Tactic

/-! # A joint law from its row-omission histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite sampling, pp. 24–25; §6.3.1, successive blocks and conditioning, pp. 189–190. Vadhan uses conditional laws of successive blocks. The omission measurements and exact feasible region are proved here. -/

namespace RowOmissionMixturePolytopeTest
open MathlibExt.Probability.RowOmissionMixturePolytope
example : restore (fun _ : Bool ↦ (1/2:ℝ)) (fun _ i : Bool ↦ if i then 1/4 else 3/4)
    (fun _ ↦ 1/2) false true=3/8 := by norm_num [restore]
end RowOmissionMixturePolytopeTest
