/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtremeRatioLogPoolRegret
import Mathlib.Tactic

open Finset InformationTheory

-- Ratios 1/2, 1 and 3/2 force mixture weight 2/5 to meet a factor of 5/4.
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    let p : Fin 3 → ℝ := ![1/6,1/3,1/2]; let q : Fin 3 → ℝ := fun _ => 1/3
    (∀ i,max (p i) (q i)≤(5/4)*(t*p i+(1-t)*q i)) ↔ t=2/5 := by
  intro p q
  have h := extreme_ratio_log_pool_regret p q (by intro i; fin_cases i <;> norm_num [p])
    (by intro i; norm_num [q]) (by norm_num [p,Fin.sum_univ_succ])
    (by norm_num [q,Fin.sum_univ_succ]) 0 2 (by intro i; fin_cases i <;> norm_num [p,q])
    (by intro i; fin_cases i <;> norm_num [p,q]) (by norm_num [p,q]) (by norm_num [p,q])
  constructor
  · intro good
    have eq := ((h.2.2.1 t ht (5/4) good).2 (by norm_num [p,q]))
    convert eq using 1; norm_num [p,q]
  · rintro rfl i
    have ok := h.2.1 i
    convert ok using 1; norm_num [p,q]
