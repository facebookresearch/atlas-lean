/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdaptivePairGainRigidity
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A cubic changes the score but not any of the two-coordinate conditional means.
example (c : ℝ) :
    let E := fun h : ℝ → ℝ => (h 1+h (-1))/2
    let f := fun x y z : ℝ => (1+x)*y+(1-x)*z+c*x*y*z
    let xy := fun x y => E (f x y); let xz := fun x z => E fun y => f x y z
    let yz := fun y z => E fun x => f x y z
    let gain := fun H : ℝ → ℝ → ℝ => E fun x => E fun y => (H x y)^2
    gain xy=2 ∧ gain xz=2 ∧ gain yz=2 ∧
      gain (fun x v => if x=1 then xy x v else xz x v)=4 := by
  intro E f xy xz yz gain; norm_num [E,f,xy,xz,yz,gain]; ring_nf; trivial
