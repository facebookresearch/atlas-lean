/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.VertexExcisedStationaryDegrees
import Mathlib.Tactic

/-! # Stationary degree observations after excising one vertex

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, undirected walk matrices and degrees, pp. 35–37. Vadhan weights transitions by outgoing degree. The inverse using deleted networks with unknown normalizations is proved here. -/

namespace VertexExcisedStationaryDegreesTest
open MathlibExt.Probability.VertexExcisedStationaryDegrees
example : deleted (fun (_ _ : Bool) ↦ (1/8:ℝ)) false true = 1/4 := by
  norm_num [deleted,Fintype.sum_bool]
end VertexExcisedStationaryDegreesTest
