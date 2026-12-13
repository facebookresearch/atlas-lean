/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SentinelWaitReflectionThreshold
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Obtain the means by summing no-hit probabilities for draws without replacement.
-- A five-site panel passes both the original and one-sentinel reflection audits;
-- two sentinels reveal the asymmetry. All six count layers have positive mass.
example :
    let t := fun (i m : ℕ) => ∑ k∈range (5+m+1),((5-i).choose k:ℚ)/(5+m).choose k
    let w : Fin 6 → ℚ := ![8/288,1/288,201/288,1/288,76/288,1/288]
    let gap := fun m => ∑ i,w i*(t i.val m-t (5-i.val) m)
    (∑ i,w i)=1 ∧ w 0≠w 5 ∧ gap 0=0 ∧ gap 1=0 ∧ gap 2≠0 := by
  norm_num [Fin.sum_univ_succ,sum_range_succ,Nat.choose]
