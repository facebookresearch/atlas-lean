/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UntiedExtremaMarginals
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : ℕ → ℝ) (pq : ∀ i<3,0<q i) (sq : ∑ i∈range 3,q i=1) :
    let p : ℕ → ℝ := fun i => if i=0 then 1/6 else if i=1 then 1/3 else 1/2
    let pre := fun u : ℕ → ℝ => fun k => ∑ i∈range k,u i
    let z := ∑ i∈range 3,q i*pre q i
    (∀ i<3,q i*pre q i/z=(if i=0 then 0 else if i=1 then 2/11 else 9/11)) →
      q 0*(1-pre q 1)/z=5/11 → q 1*(1-pre q 2)/z=6/11 → ∀ i<3,q i=p i := by
  intro p pre z h l m
  have th := (untied_extrema_marginals 3 (by decide) q p pq
    (by intro i hi; interval_cases i <;> norm_num [p]) sq (by norm_num [p,sum_range_succ])).mp
  apply th; refine ⟨?_,?_,?_⟩
  · intro i hi; have eq := h i hi
    interval_cases i <;> norm_num [p,pre,z,sum_range_succ] at eq ⊢ <;> exact eq
  · convert l using 1; norm_num [p,sum_range_succ]
  · convert m using 1; norm_num [p,sum_range_succ]
