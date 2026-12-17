/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedSliceHammingWeightShifts
import Mathlib.Tactic

/-! # Unknown mismatch costs with fixed-weight reference words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan counts differing coordinates for ordinary relative distance. This inverse allows heterogeneous unknown costs and restricts the probes to one weight. -/

namespace FixedSliceHammingWeightShiftsTest
open MathlibExt.InformationTheory.FixedSliceHammingWeightShifts

example : distance (fun b : Bool ↦ if b then 3 else -2) {false}=0 := by
  norm_num [distance,Fintype.sum_bool]

end FixedSliceHammingWeightShiftsTest
