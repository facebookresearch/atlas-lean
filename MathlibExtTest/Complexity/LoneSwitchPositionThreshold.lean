/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LoneSwitchPositionThreshold
import Mathlib.Tactic

-- Sum actual six-observation stationary word probabilities with the unique change
-- immediately after position i. The stationary start probabilities are calculated
-- from each chain's transition chances, rather than treating directions as equiprobable.
private def lone (u v : ℚ) (i : ℕ) : ℚ :=
  let start := (1-v)/(2-u-v)
  start*u^(i-1)*(1-u)*v^(5-i)+(1-start)*v^(i-1)*(1-v)*u^(5-i)

example :
    let read := fun i => (lone (1/3) (2/3) i+lone (1/2) (1/2) i)/2
    let swap := fun i => (lone (1/3) (2/3) i+lone (1/2) (1/4) i)/2
    2*(read 2)^2<read 3*(read 1+read 3) ∧
      2*(swap 2)^2=swap 3*(swap 1+swap 3) := by
  norm_num [lone]
