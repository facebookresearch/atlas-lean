/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoMomentOddsUpdateRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two different populations have the same first two moments, but their updates
-- attain opposite endpoints. Averaging the two populations gives the midpoint.
example :
    let f := fun x : ℚ => 2*x/(1+x)
    let A := fun h : ℚ → ℚ => (h 0+2*h (3/4))/3
    let B := fun h : ℚ → ℚ => (2*h (1/4)+h 1)/3
    A id=1/2 ∧ B id=1/2 ∧ A (fun x => x^2)=3/8 ∧ B (fun x => x^2)=3/8 ∧
      A f=4/7 ∧ B f=3/5 ∧ (A f+B f)/2=41/70 := by
  intro f A B; norm_num [f,A,B]
