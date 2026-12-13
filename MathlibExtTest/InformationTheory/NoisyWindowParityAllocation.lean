/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NoisyWindowParityAllocation
import Mathlib.Tactic

-- At reliability 3/4, with total empty probability 1/4, equal windows lose to one window.
example :
    let edge := fun x : ℝ => |(7/8)*x+(1/8)*(x^2-x)|+|(1/8)*x+(7/8)*(x^2-x)|
    edge (1/2)*edge (1/2) < (1/4)*(3/4)*(2-1/4) := by
  have h := @InformationTheory.noisy_window_parity_allocation (3/4) (1/2) (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_le_of_ne
  · convert h.1 using 1 <;> norm_num
  · intro e
    have bad := h.2.mp (by convert e using 1 <;> norm_num)
    norm_num at bad
