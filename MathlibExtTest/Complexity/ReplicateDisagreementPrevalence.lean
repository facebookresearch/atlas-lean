/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReplicateDisagreementPrevalence
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let a : Bool → ℝ := fun i => if i then 3/4 else 1/4
    let b : Bool → ℝ := fun i => if i then 1/4 else 3/4
    let m := fun (t : ℝ) i => t*a i+(1-t)*b i
    let d := fun t : ℝ => ∑ i,m t i*2*(t*a i/m t i)*(1-t*a i/m t i)
    d (1/4)=3/10 ∧ d (3/4)=3/10 ∧ d (1/2)=3/8 := by
  intro a b m d; norm_num [d,m,a,b,Fintype.sum_bool]
