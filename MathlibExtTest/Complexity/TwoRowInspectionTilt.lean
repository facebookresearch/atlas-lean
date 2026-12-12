/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRowInspectionTilt
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun i : ℕ => if i=1 then (1/2:ℝ) else 1/4
    let q := fun i : ℕ => if i=0 then (1/9:ℝ) else 4/9
    let f := fun i : ℕ => if i=0 then (1:ℝ) else 1/2
    let T := fun (r e : ℕ → ℝ) k i => e i*r (i+k)/(∑ j∈range 2,e j*r (j+k))
    (∀ k≤1,∀ i≤1,T p (fun _ => 1) k i=T q f k i) ∧
      (∑ i∈range 3,(i:ℝ)*p i)≠∑ i∈range 3,(i:ℝ)*q i := by
  intro p q f T
  have h := two_row_inspection_tilt 1 p q (fun _ => 1) f
    (by intro i hi; interval_cases i <;> norm_num [p])
    (by intro i hi; interval_cases i <;> norm_num [q]) (by intro i hi; norm_num)
    (by intro i hi; interval_cases i <;> norm_num [f])
    (by norm_num [p,sum_range_succ]) (by norm_num [q,sum_range_succ])
  refine ⟨h.1.mpr ⟨4/9,by norm_num,2,by norm_num,1,by norm_num,?_,?_⟩,?_⟩
  · intro i hi; interval_cases i <;> norm_num [p,q]
  · intro i hi; interval_cases i <;> norm_num [f]
  · norm_num [p,q,sum_range_succ]
