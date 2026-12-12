/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicRejectionSecondPass
import Mathlib.Tactic

/-! # Two-pass calibration of cyclic rejection routing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, sampling, pp. 24–25; §2.4.2, finite transitions, pp. 35–37. Vadhan samples finite laws and propagates them through transitions. The two-pass identifiability and stationary exception are proved here. -/

open MathlibExt.Probability.CyclicRejectionSecondPass
example : advance (Equiv.swap false true) (fun _ ↦ 1/2) (fun i ↦ if i then 1/2 else 0) false = 3/4 := by
  norm_num [advance]
