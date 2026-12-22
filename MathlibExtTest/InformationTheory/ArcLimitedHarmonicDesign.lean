/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ArcLimitedHarmonicDesign
import Mathlib.Tactic

open Real Set InformationTheory

-- With half-span capped at π/2 the largest volume is two; both the full
-- half-span and a centered middle phase are necessary.
example (w u : ℝ) (ew : w∈Ioc (0:ℝ) (π/2)) (eu : |u|≤w) :
    |(cos u-cos (-w))*(sin w-sin (-w))-(sin u-sin (-w))*(cos w-cos (-w))|=2 ↔
      w=π/2 ∧ u=0 := by
  have e := (arc_limited_harmonic_design (π/2) (by constructor <;> linarith only [pi_pos])).2.2
    w ew u eu
  have m : min (π/2) (2*π/3)=π/2 := min_eq_left (by linarith only [pi_pos])
  have iff := e.2.2
  simp only [m,cos_neg,sin_neg,sub_self,mul_zero,sub_zero,cos_zero,cos_pi_div_two,
    sin_pi_div_two] at iff ⊢
  convert iff using 2; norm_num
