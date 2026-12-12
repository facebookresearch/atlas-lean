/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnanimityPollInformationSwitch
import Mathlib.Tactic

open InformationTheory Real

-- When the plus/minus imbalance is 1/2, the triple strictly beats the quartet.
example : let d := (1/2:ℝ)
    let P := fun (k : ℕ) (x : ℝ) => ((1+x)/2)^k+((1-x)/2)^k
    let J := fun k : ℕ => (deriv (P k) d)^2/((k:ℝ)*P k d*(1-P k d))
    J 4<J 3 := by
  intro d P J
  have z := (unanimity_poll_information_switch d (by constructor <;> norm_num [d])).2.2.2
  apply z.mpr
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  dsimp only [d]; nlinarith only [h,sq_nonneg (sqrt 5-9/4)]
