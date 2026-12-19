/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignConventionNoChangeBand
import Mathlib.Tactic

-- Propagate actual positive-only and negative-only hidden-state paths.
-- Convention signs have stationary weights (2/3,1/3) and refresh at 1/2;
-- source signs are independent with positive probability 3/4.
example :
    let start := fun z : ℚ => ((2/3)*z,(1/3)*(1-z))
    let step := fun (z : ℚ) (w : ℚ × ℚ) =>
      (z*((5/6)*w.1+(1/3)*w.2),(1-z)*((1/6)*w.1+(2/3)*w.2))
    let path := fun (z : ℚ) n => (step z)^[n] (start z)
    let read := fun n => (path (3/4) n).1+(path (3/4) n).2+(path (1/4) n).1+(path (1/4) n).2
    read 1=41/72 ∧ read 2=49/144 ∧ read 3=1075/5184 ∧
      8*read 3=1+3*(5/36)+3*(1/12)+(5/36)^2-(1/18)^2+(1/18)*(5/36)-(1/18)*(1+5/36)*(1/2) := by
  norm_num [Function.iterate_succ_apply']
