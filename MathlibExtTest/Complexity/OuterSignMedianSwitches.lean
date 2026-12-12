/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OuterSignMedianSwitches
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Direct average over all 64 triples; both signs at each magnitude are present.
example (p : ℝ) :
    let E := fun f : ℝ → ℝ => ((1-p)*(f 1+f (-1))+p*(f 7+f (-7)))/2
    let median := fun a b c : ℝ => max (min a b) (min (max a b) c)
    (E fun a => E fun b => E fun c => ((a+b+c)/3)^2)=(1+48*p)/3 ∧
      (E fun a => E fun b => E fun c => (median a b c)^2)=1+48*(3*p^2-p^3)/2 := by
  intro E median; constructor <;> norm_num [E,median,min_def,max_def] <;> ring
