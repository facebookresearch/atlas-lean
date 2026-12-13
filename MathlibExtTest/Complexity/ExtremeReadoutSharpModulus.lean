/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExtremeReadoutSharpModulus
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Derive the two raw CDFs without using the readout formula: count exactly j
-- observations below the cutoff, then apply the hidden selection rule.
example (x p : ℝ) :
    let raw := fun n : ℕ => ∑ j∈range (n+1),(n.choose j:ℝ)*x^j*(1-x)^(n-j)*
      ((if j=n then p else 0)+(if 0<j then 1-p else 0))
    3*raw 2-2*raw 3=3*x^2-2*x^3 ∧
      raw 2-raw 3=x*(1-x)*(x+p-1) := by
  intro raw; norm_num [raw,sum_range_succ,Nat.choose]; constructor <;> ring
