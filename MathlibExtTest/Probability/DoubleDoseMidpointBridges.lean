/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubleDoseMidpointBridges
import Mathlib.Tactic

/-! # Selective midpoint registration on walk bridges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes finite random-walk transitions. The endpoint-conditioned two-dose experiment and its identifiability criterion are derived here. -/

namespace DoubleDoseMidpointBridgesTest
open MathlibExt.Probability.DoubleDoseMidpointBridges

example : readout (fun _ _ : Bool ↦ 1/2) (fun i ↦ if i then 2 else 1) false true true 2=4/5 := by
  norm_num [readout,Fintype.sum_bool]

end DoubleDoseMidpointBridgesTest
