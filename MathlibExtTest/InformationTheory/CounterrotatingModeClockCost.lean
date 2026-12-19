/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CounterrotatingModeClockCost
import Mathlib.Tactic

open InformationTheory Finset

-- For these damped oscillations the feasible-delay interval is reversed. No mean works.
example (m : ℝ) : let Y := fun k d u v : ℝ => let w := k*v-d*u; let x := k*w-d*v
      let y := k*x-d*w; (![u,v,w,x,y,k*y-d*x] : Fin 6 → ℝ)
    let K := fun (p : Fin 6 → ℝ) k d => ∀ u v : ℝ,(∑ i,p i*Y k d u v i)=0
    ¬∃ p : Fin 6 → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∑ i,(i.val:ℝ)*p i)=m ∧
      K p 1 (1/3) ∧ K p (-1) (3/4) := by
  intro Y K h
  have iff' := counterrotating_mode_clock_cost (1/2) (1/3) (3/4) m
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [show 2*(1/2:ℝ)=1 by norm_num,show -2*(1/2:ℝ)= -1 by norm_num] at iff'
  obtain ⟨lo,hi⟩ := iff'.mp h
  norm_num at lo hi; linarith only [lo,hi]
