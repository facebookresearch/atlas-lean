/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalParityExposureVolume
import Mathlib.Tactic

open InformationTheory

-- At one-third and two-thirds retention any positive size-two component
-- makes the area strictly greater than the singleton floor 2/9.
example (u v w : ℝ) (un : 0≤u) (vp : 0<v) (wn : 0≤w) (total : u+v+w=1) :
    let R := fun s : ℝ => (1-2*(v/2+w)*s+4*(w/3)*s^2)/(1-(v/2+w)*s+(w/3)*s^2)
    2/9 < |(1/3)*(2-R (1/3))*(2/3)^2*(R (2/3)-4)-(2/3)*(2-R (2/3))*(1/3)^2*(R (1/3)-4)| := by
  intro R
  have h := conditional_parity_exposure_volume (1/3) (2/3) (by norm_num) (by norm_num)
    (by norm_num) u v w un vp.le wn total
  have ne := h.2.not.mpr (by intro one; linarith only [one,vp,wn,total])
  convert lt_of_le_of_ne h.1 (Ne.symm ne) using 1; norm_num
