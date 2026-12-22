/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NeutralEvidenceExitCalibration
import Mathlib.Tactic

open Real InformationTheory

-- Verdict fraction 9/25 and mean exit time seven determine rates 6/25 and 8/25.
example (a b : ℝ) (ha : 0<a) (hb : 0<b) (hs : a+b≤1)
    (p : a^2/(a^2+b^2)=9/25) (m : 2*(a+b)/(a^2+b^2)=7) : a=6/25 ∧ b=8/25 := by
  have h := (neutral_evidence_exit_calibration a b ha hb hs).2.2.2
  rw [p,m] at h
  norm_num [Real.sqrt_div (by norm_num : (0:ℝ)≤9)] at h
  exact h
