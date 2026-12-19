/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalRaceWindowRay
import Mathlib.Tactic

open InformationTheory

-- At widths five and seven, balanced readings 6/7 and 8/9 admit every contrast from 5/7 on.
example (C : ℝ) : (∃ G>0,∃ H>0,H≤G*C ∧ G-H/(5+C)=6/7 ∧ G-H/(7+C)=8/9) ↔ 5/7≤C := by
  have h := (reciprocal_race_window_ray 5 7 2 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 rfl |>.2 C
  norm_num only [zero_div,Prod.mk.injEq,and_true] at h
  convert h using 1
