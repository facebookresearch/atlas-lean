/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HypergeometricSizeTriple
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Sum the ordinary hypergeometric probabilities, rather than generating moments
-- from the parameter ratios. The third readings distinguish this two-moment alias.
example :
    let E := fun (N n k j : ℕ) => (∑ i∈range (k+1),
      (i.descFactorial j:ℚ)*(k.choose i)*((N-k).choose (n-i)))/(N.choose n)
    E 10 4 4 1=8/5 ∧ E 15 8 3 1=8/5 ∧ E 10 4 4 2=8/5 ∧ E 15 8 3 2=8/5 ∧
      E 10 4 4 3≠E 15 8 3 3 := by
  intro E; norm_num [E,Finset.sum_range_succ,Nat.descFactorial,Nat.choose]
