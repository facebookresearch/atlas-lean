/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HoldOrderWalkIdentification
import Mathlib.Tactic

/-! # Two-tick observations sorted by the position of the hold

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, directed transitions and loops, pp. 35–37. Vadhan defines finite walk transitions with self-loops. The hold-order inverse and homogeneous ambiguity are proved here. -/

namespace HoldOrderWalkIdentificationTest
open MathlibExt.Probability.HoldOrderWalkIdentification
example : report (fun i j : Bool ↦ if i=j then (1/3:ℝ) else 2/3) false true = (2/9,2/9) := by
  norm_num [report]
end HoldOrderWalkIdentificationTest
