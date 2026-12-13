/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SelectiveNoiseGateMemory
import Mathlib.Tactic

-- Propagate all inactive/active path weights for two different gate
-- chains, including the mass outside the susceptible part at both levels.
-- Their first and second complete readings match but their third differ.
example :
    let step := fun (s r z : ℚ) (w : ℚ × ℚ) =>
      (w.1*(1-(1-r)*s)+w.2*((1-r)*(1-s)),z*(w.1*((1-r)*s)+w.2*(r+(1-r)*s)))
    let part := fun (s r z a : ℚ) (n : ℕ) =>
      let p := (step s r z)^[n] (1-s,s*z)
      z*(1-a+a*(p.1+p.2))
    let first := fun n => part (1/2) (1/5) (1/2) (1/4) n+part (1/2) (1/5) (1/4) (1/5) n
    let second := fun n => part (1/4) (7/15) (1/2) (1/2) n+part (1/4) (7/15) (1/4) (2/5) n
    first 0=second 0 ∧ first 1=second 1 ∧ first 2≠second 2 := by
  norm_num [Function.iterate_succ_apply']
