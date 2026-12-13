/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindBandControlSynergy
import Mathlib.Tactic

open InformationTheory Set

-- Neither coordinate alone helps at a=1/2, d=1/4, b=1/4. The only way to
-- save 1/512 uniformly uses opposite coefficients -1/32 and 1/32.
example (x y : ℝ) :
    (∀ t∈Icc (0:ℝ) (1/4) ∪ Icc (3/4:ℝ) 1,
      1/512≤2*x*(t-1/2)+2*y*(t^2-1/4)-x^2-y^2) ↔ x= -(1/32) ∧ y=1/32 := by
  have h := (blind_band_control_synergy (1/2) (1/4) (1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 x y
  convert h using 1 <;> norm_num
