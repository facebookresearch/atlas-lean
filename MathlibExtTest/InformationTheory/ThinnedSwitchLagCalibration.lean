/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThinnedSwitchLagCalibration
import Mathlib.Tactic

open InformationTheory Set

-- When both directional probabilities and the original detector retention equal one half,
-- any alternative retention strictly above one quarter and at most one can fit.
example (Q : ℝ) :
    let T := fun a b q : ℝ =>
      let l := b/(a+b)*a; let r := a/(a+b)*b
      (q*(l+r),q^2*(l*b+r*a),q^2*(l*((1-b)*b+b*a)+r*((1-a)*a+a*b)))
    (∃ A∈Ioo (0:ℝ) 1,∃ B∈Ioo (0:ℝ) 1,Q∈Ioc (0:ℝ) 1 ∧ T A B Q=T (1/2) (1/2) (1/2)) ↔
      Q∈Ioc (1/4:ℝ) 1 := by
  intro T
  have h := thinned_switch_lag_calibration (1/2) (1/2) (1/2) Q (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  convert h using 1; norm_num [T]
