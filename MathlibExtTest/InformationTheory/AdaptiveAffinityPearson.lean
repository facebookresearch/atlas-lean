/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AdaptiveAffinityPearson

open InformationTheory Real

-- A deterministic history-dependent row versus a fair reference has row second moment two.
example (n : ℕ) := (adaptive_affinity_pearson
  (fun (h : List Bool) (x : Bool) => if x = h.head?.getD false then (1 : ℝ) else 0)
  (fun _ _ => (1 : ℝ) / 2) (by intros; split <;> norm_num) (by norm_num)
  (by intro h; simp) (by norm_num) (fun _ => 1) (fun _ => 2) (by norm_num) (by norm_num)
  (by
    intro h; cases h.head?.getD false <;> norm_num <;>
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num)))
  (by intro h; cases h.head?.getD false <;> norm_num) n).2
