/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FixedExposureBridgeLoss
import Mathlib.Tactic

/-! # Bridge prices under prescribed per-key exposures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan considers static lookup tables. These randomized proposals must instead allocate each prescribed amount across two independent lookups. -/

namespace FixedExposureBridgeLossTest
open MathlibExt.Probability.FixedExposureBridgeLoss

example : loss (fun _ : Bool ↦ 1) (fun _ ↦ 3) (fun _ ↦ 1/2) = 3/2 ∧
    loss (fun _ : Bool ↦ 1) (fun _ ↦ 3) (fun b ↦ if b then 1 else 0) = 0 := by
  norm_num [loss, Fintype.sum_bool]

end FixedExposureBridgeLossTest
