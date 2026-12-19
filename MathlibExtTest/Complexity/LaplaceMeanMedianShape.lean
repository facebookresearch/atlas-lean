/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LaplaceMeanMedianShape
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Check the median against the right-tail survival law itself, then reconstruct
-- the mode from the mean and the two scales. This is not a sample quantile claim.
open Real in
example (a b m : ℝ) (pb : 0<b) (ba : b<a) :
    let med := m+a*log (2*a/(a+b)); let mean := m+a-b
    a/(a+b)*exp (-(med-m)/a)=1/2 ∧ mean-a+b=m ∧
      (mean-med)/a=1-log 2+log (1+b/a)-b/a := by
  intro med mean; have pa := pb.trans ba; have den := add_pos pa pb
  have pos : 0<2*a/(a+b) := by positivity
  have eq : -(med-m)/a= -log (2*a/(a+b)) := by dsimp only [med]; field_simp; ring
  refine ⟨?_,by dsimp only [mean]; ring,?_⟩
  · rw [eq,exp_neg,exp_log pos]; field_simp
  · have r : 2*a/(a+b)=2/(1+b/a) := by field_simp
    rw [show med=m+a*log (2/(1+b/a)) by dsimp only [med]; rw [r],log_div (by norm_num) (by positivity)]
    dsimp only [mean]; field_simp; ring
