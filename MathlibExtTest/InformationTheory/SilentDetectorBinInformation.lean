/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SilentDetectorBinInformation
import Mathlib.Tactic

open Real InformationTheory

-- For unit-width bins, a half-life of one bin, and half the detectors active,
-- a hit-count-preserving perturbation retains information 1/12 in its bin label.
example : let F := fun t b : ℝ => (1/2+b*t)*(1-exp (-(log 2+t)*1))
    let L := fun t b : ℝ => F t b*exp (-(log 2+t)*1)
    let d := deriv (fun t => F t (-(1/3))) 0; let e := deriv (fun t => L t (-(1/3))) 0
    d^2/(1/4)+e^2/(1/8)+(d+e)^2/(5/8)=1/12 := by
  intro F L d e
  have h := (silent_detector_bin_information (log 2) 1 (1/2) (log_pos (by norm_num))
    (by norm_num) (by constructor <;> norm_num)).2.2.1
  have z : exp (-(log 2)*1)=(1/2:ℝ) := by rw [mul_one,exp_neg,exp_log (by norm_num)]; norm_num
  simp only [z] at h
  convert h using 1 <;> norm_num [F,L,d,e]
