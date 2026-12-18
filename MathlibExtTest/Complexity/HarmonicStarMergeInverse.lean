/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HarmonicStarMergeInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) (pt : 0<t) (z : Fin 2 → ℝ) (pz : ∀ i,0<z i) (mass : t+(∑ i,z i)=1)
    (obs : ∀ i,t*z i/(t+z i)=1/6) :
    (t=1/3 ∧ z=fun _ => 1/3) ∨ (t=1/2 ∧ z=fun _ => 1/4) := by
  -- The two anchor candidates for equal readings are the roots of the total-mass equation.
  have eq i : z i*(6*t-1)=t := by
    have h := (div_eq_div_iff (add_pos pt (pz i)).ne' (by norm_num : (6:ℝ)≠0)).mp (obs i)
    linear_combination h
  have f : (6*t-1)*(t-1)+2*t=0 := by
    have h : t+(z 0+z 1)=1 := by simpa [Fin.sum_univ_succ] using mass
    linear_combination (6*t-1)*h-eq 0-eq 1
  have roots : (3*t-1)*(2*t-1)=0 := by linear_combination f
  rcases mul_eq_zero.mp roots with h|h
  · left; constructor; · linarith only [h]
    funext i; have u := eq i; rw [show t=1/3 by linarith only [h]] at u; linarith only [u]
  · right; constructor; · linarith only [h]
    funext i; have u := eq i; rw [show t=1/2 by linarith only [h]] at u; linarith only [u]
