/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SlidingMajorityVariance
import Mathlib.Tactic

open Finset InformationTheory

-- With fair input bits, the count of three consecutive overlapping majority
-- outputs has variance 11/8 rather than the independent-output value 3/4.
example : let cov := fun j : ℕ => if j=0 then (1/4:ℝ) else if j=1 then 1/8 else
        if j=2 then 1/16 else 0
    (∑ i ∈ range 3,∑ j ∈ range 3,cov (Nat.dist i j))=11/8 := by
  intro cov
  have h := sliding_majority_variance (1/2) (by constructor <;> norm_num)
  have v := h.2.2.2.2.2.2 1
  convert v using 1 <;> norm_num [cov,Finset.sum_range_succ,Nat.dist]
