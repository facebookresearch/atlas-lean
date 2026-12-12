/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CauchyTwoArcBitDesign
import Mathlib.Tactic

open InformationTheory Real MeasureTheory

-- For two half-circle bits and a balanced split, changing only the relative
-- angle leaves the exact squared sine efficiency.
example (a b : ℝ) :
    let u := fun x : ℝ => (∫ t in x-π/2..x+π/2,cos t)/(2*π)
    let v := fun x : ℝ => (∫ t in x-π/2..x+π/2,sin t)/(2*π)
    let T := fun x y : ℝ => (1/2)*(u a*x+v a*y)^2/(1/4)+(1/2)*(u b*x+v b*y)^2/(1/4)
    T 1 0*T 0 1-((T 1 1-T 1 0-T 0 1)/2)^2=4/π^4*(sin (b-a))^2 := by
  intro u v T
  have q : π/2∈Set.Ioo (0:ℝ) π := by constructor <;> linarith only [pi_pos]
  have h := (cauchy_two_arc_bit_design a b (π/2) (π/2) (1/2) q q (by constructor <;> norm_num)).1
  have occ : π/2/π*(1-π/2/π)=1/4 := by field_simp [pi_ne_zero]; ring
  simp only [occ,sin_pi_div_two,show 1-(1/2:ℝ)=1/2 by norm_num] at h
  exact h.trans (by field_simp [pi_ne_zero]; ring)
