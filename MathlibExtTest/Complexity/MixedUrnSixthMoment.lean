/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedUrnSixthMoment
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Sum the hypergeometric sign parity directly, multiply by the batch share and
-- independent sign fidelity. The pair/quartet agree, but the unseen sixth differs.
example :
    let par := fun (n j : ℕ) => (∑ k∈range (j+1),(-1:ℚ)^k*n.choose k*n.choose (j-k))/(2*n).choose j
    let read := fun (n : ℕ) (w f : ℚ) (j : ℕ) => w*f^j*par n (2*j)
    (let x := read 4 (7/10) (1/2); let y := read 5 (9/14) (7/10)
     x 1= -1/20 ∧ y 1= -1/20 ∧ x 2=3/200 ∧ y 2=3/200 ∧ x 3≠y 3) := by
  intro par read; norm_num [par,read,Finset.sum_range_succ,Nat.choose]
