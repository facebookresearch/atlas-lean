/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ItemCountJointRecovery
import Mathlib.Tactic

open Finset InformationTheory

-- The two observed histograms constrain the sensitive masses without independence.
example (x : ℕ → ℝ) (first : 1/2 = 2/3-x 0) (next : 1/3 = 1/3-x 1+x 0)
    (last : 1/6 = x 1) : x 0=1/6 ∧ x 1=1/6 := by
  let p := fun i : ℕ => if i=0 then (2/3:ℝ) else 1/3
  let q := fun i : ℕ => if i=0 then (1/2:ℝ) else if i=1 then 1/3 else 1/6
  have h := item_count_joint_recovery 1 p q (by norm_num [p,q,sum_range_succ])
  have inv := (h.1 x).mp ⟨first,by intro i hi; interval_cases i; exact next,last⟩
  constructor
  · convert inv 0 (by decide) using 1; norm_num [p,q,sum_range_succ]
  · convert inv 1 (by decide) using 1; norm_num [p,q,sum_range_succ]
