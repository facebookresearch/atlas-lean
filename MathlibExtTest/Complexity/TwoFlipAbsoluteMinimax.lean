/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoFlipAbsoluteMinimax
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- An oriented observation of two bits produces the count loss only after
-- pooling the two different one-success words. Check it from the four outcomes.
example (x a b c : ℝ) :
    let E := fun f : Bool → ℝ => (1-x)*f false+x*f true
    let action := fun i j : Bool => if i && j then c else if i || j then b else a
    (E fun i => E fun j => |action i j-x|)=(1-x)^2*|a-x|+2*x*(1-x)*|b-x|+x^2*|c-x| := by
  intro E action; simp [E,action]; ring

-- The usual empirical count proportion is not minimax: its risk is 1/4 at 1/2.
example : (1/2:ℚ)^2*|0-1/2|+2*(1/2)*(1-1/2)*|1/2-1/2|+(1/2)^2*|1-1/2|=1/4 := by norm_num
