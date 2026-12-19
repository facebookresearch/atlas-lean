/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRetainedThinningAlias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun j : ℕ => (if Even j then (1:ℝ) else 2)/(j.factorial:ℝ)
    (∃ s>0,∀ j,p (j+2)*((j+2).choose 2:ℝ)*(1/2)^2*(1-1/2)^j=s*(p j*(1-1/2)^j)) ∧
      ¬∃ t>0,∀ j,(j.factorial:ℝ)*p j=p 0*t^j := by
  intro p; have pp i : 0<p i := by dsimp only [p]; split_ifs <;> positivity
  have h := two_retained_thinning_alias p pp (1/2) (by constructor <;> norm_num)
  have val j : (j.factorial:ℝ)*p j=if Even j then (1:ℝ) else 2 := by
    dsimp only [p]; field_simp [(by exact_mod_cast (Nat.factorial_pos j).ne' : (j.factorial:ℝ)≠0)]
  have f k : ((2*k).factorial:ℝ)*p (2*k)=p 0*(1:ℝ)^k ∧
      ((2*k+1).factorial:ℝ)*p (2*k+1)=p 1*(1:ℝ)^k := by
    rw [val,val]; simp [p]
  have fits := h.1.mpr ⟨1,zero_lt_one,f⟩
  refine ⟨fits,?_⟩; obtain ⟨s,ps,all⟩ := fits
  have ⟨eq,iff⟩ := h.2 s ps all; intro level; have z := iff.mp level
  rw [eq] at z; norm_num [p] at z
