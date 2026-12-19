/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeletionCohortSingletonMonotonicity
import Mathlib.Tactic

-- Both cohorts come from independent sites. Compare all eight configurations
-- after weighting by their actual positive odds, so the cohort denominators
-- include the changing probability that a run was kept at all.
example :
    let obs := fun (a b c : ℚ) =>
      let w := fun (x y z : Bool) => (if x then a else 1)*(if y then b else 1)*(if z then c else 1)
      let keep := fun (x y z : Bool) => (if x then 1 else 0)+(if y then 1 else 0)+(if z then 1 else 0 : ℕ)
      let total := fun (e : ℕ → Bool) => ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        if e (keep x y z) then w x y z else 0
      let near := total (fun k => decide (k≤1)); let single := total (fun k => decide (k=2))
      ((w true false false+w false false false/3)/near,
        (w false true false+w false false false/3)/near,
        (w false false true+w false false false/3)/near,w false true true/single)
    obs 1 1 3=(2/9,2/9,5/9,3/7) ∧ obs (5/3) (5/3) (14/3)=(2/9,2/9,5/9,14/33) := by norm_num
