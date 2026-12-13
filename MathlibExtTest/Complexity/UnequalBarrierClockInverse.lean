/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnequalBarrierClockInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate three increments rather than using the backward recursion. The
-- far-side change at time three occurs even though a near exit is possible at one.
example :
    let E := fun f : ℤ → ℚ => (f 1+2*f (-1))/3
    let H := fun B : ℤ => E fun i => E fun j => E fun k =>
      if 1 ≤ i ∨ 1 ≤ i+j ∨ 1 ≤ i+j+k ∨ i ≤ -B ∨ i+j≤ -B ∨ i+j+k≤ -B then 1 else 0
    H 3=19/27 ∧ H 4=11/27 ∧ H 3-H 4=(1-1/3)^3 := by
  intro E H; norm_num [H,E]
