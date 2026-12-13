/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedShareCutNoiseCalibration
import Mathlib.Tactic

/-! # Identifying cut weights using paired error sharing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines a graph cut objective. The shared-error replica comparisons and their inverse are derived here. -/

namespace PairedShareCutNoiseCalibrationTest
open MathlibExt.Combinatorics.PairedShareCutNoiseCalibration

example : paired (fun i j : Bool ↦ if i=j then 0 else 2) (fun _ ↦ 1) false true=12 := by
  norm_num [paired,Fintype.sum_bool]

end PairedShareCutNoiseCalibrationTest
