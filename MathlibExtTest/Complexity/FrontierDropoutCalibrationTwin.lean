/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FrontierDropoutCalibrationTwin
import Mathlib.Tactic

-- Compute the three CDF readings directly. Survey pairs with reciprocal
-- omission probabilities (2,5) and (3,3) can agree on two ordered cuts;
-- breaking the reciprocal-line condition at a third cut separates them.
example :
    let R := fun (a b u v : ℚ) =>
      let f := 1/(1+u*a); let g := 1/(1+v*b)
      (f*g,(1-1/u)*f*g+g/u,(1-1/v)*f*g+f/v)
    R 1 (1/3) 2 5=R 1 (1/3) 3 3 ∧ R (1/2) (1/5) 2 5=R (1/2) (1/5) 3 3 ∧
      R (1/3) (1/8) 2 5≠R (1/3) (1/8) 3 3 := by norm_num
