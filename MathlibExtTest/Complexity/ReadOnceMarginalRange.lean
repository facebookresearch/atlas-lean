/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReadOnceMarginalRange
import Mathlib.Tactic

open MathlibExt.Probability.MarginalGate Finset
open scoped BigOperators

example :
    let p : Set.Icc (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
    let a := MathlibExt.Probability.MarginalGate.leaf p
    let T := MathlibExt.Probability.MarginalGate.join true a a
    ∃ w : T.Input → ℝ,T.fits w ∧ (∑ x,if T.bit x then w x else 0)=1/3 := by
  intro p a T; apply (read_once_marginal_range T _).mpr; norm_num [T,a,p,bounds]
