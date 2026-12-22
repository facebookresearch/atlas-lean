/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MaximumCouplingTroughInverse
import Mathlib.Tactic

-- Use the three original joint-CDF formulas rather than the piecewise defect.
-- Fix crossings 6 and 8. A second model with the same two crossings but a
-- different turning point cannot be obtained by changing the mixture size alone.
example :
    let gap := fun (a b u v x : ℝ) =>
      let A := min 1 (x/a); let B := min 1 (x/b)
      (1-u-v)*(A*B)+u*min A B+v*max 0 (A+B-1)-A*B
    let f := gap 10 20 (3/10) (1/5); let g := gap 12 16 (1/4) (1/4)
    f 6=0 ∧ g 6=0 ∧ f 8=0 ∧ g 8=0 ∧
      f (20/3)<f (48/7) ∧ g (48/7)<g (20/3) ∧ f (20/3)<0 ∧ g (48/7)<0 := by
  norm_num [min_def,max_def]
