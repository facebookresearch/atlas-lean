/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityOverlapBankCensus
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Average over all numbers of shared coordinates using the actual
-- hypergeometric cell counts, not the forward-difference equations.
-- Set the two detector baselines to agree at zero overlap.
example :
    let R := fun (m n : ℕ) (t g : ℚ) (j : ℕ) => g*((∑ k∈range (j+1),
      (Nat.choose j k:ℚ)*Nat.choose (n-j) (m-k)*(1+t)^k)/Nat.choose n m-1)
    (∀ j : Fin 4,R 5 7 1 1 j.val=R 6 10 (6/5) (125/126) j.val) ∧
      R 5 7 1 1 4≠R 6 10 (6/5) (125/126) 4 := by
  intro R; constructor
  · intro j; fin_cases j <;> norm_num [R,Finset.sum_range_succ,Nat.choose]
  · norm_num [R,Finset.sum_range_succ,Nat.choose]
