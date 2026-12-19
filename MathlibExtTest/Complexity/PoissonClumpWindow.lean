/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PoissonClumpWindow
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Direct convolution, summing only the double-burst counts that can produce k units.
example (x y z : ℝ) (px : 0<x) (eff : 0<z) :
    let H := fun k : ℕ => z*∑ i∈range (k/2+1),x^(k-2*i)/(k-2*i).factorial*y^i/i.factorial
    H 2/H 1=(x^2/2+y)/x ∧ H 3/H 1=(x^3/6+x*y)/x ∧
      H 4/H 1=(x^4/24+x^2*y/2+y^2/2)/x := by
  intro H; norm_num [H,Finset.sum_range_succ,Nat.factorial]
  refine ⟨?_,?_,?_⟩ <;> field_simp
