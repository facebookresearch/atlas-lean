/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PeriodicStickyPhaseInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute phase probabilities by pushing a Bernoulli law through the transition rows.
example :
    let A := fun p : ℚ => (1-p)*(1/8)+p*(5/8); let B := fun p : ℚ => (1-p)*(1/2)+p*(3/4)
    let u : ℚ := 17/28; let v : ℚ := 3/7; let x : ℚ := 7/12; let y : ℚ := 14/31
    let U := (v-u)/(x-u); let V := (u-v)/(y-v)
    A u=v ∧ B v=u ∧ B (A (A x))=x ∧ A (B (B y))=y ∧
      8*(8-U)*(8-V)=1 ∧ 8-U=1/2 ∧ 8-V=1/4 := by
  intro A B u v x y U V; norm_num [A,B,u,v,x,y,U,V]

-- Without the fourth boundary, two strictly interior kernels fit the same three
-- stationary probabilities, even when both phases are named.
example :
    let r := fun a b c d : ℚ => let A := fun t => c+a*t; let B := fun t => d+b*t
      (A (1/2),B (3/5),B (A (A (77/150))),A (B (B (91/155))))
    r (1/2) (1/4) (7/20) (7/20)=(3/5,1/2,77/150,91/155) ∧
      (r (1/4) (16/31) (19/40) (59/310)).1=3/5 ∧
      (r (1/4) (16/31) (19/40) (59/310)).2.1=1/2 ∧
      (r (1/4) (16/31) (19/40) (59/310)).2.2.1=77/150 ∧
      (r (1/4) (16/31) (19/40) (59/310)).2.2.2≠91/155 := by
  intro r; norm_num [r]
