/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MedianReplacementCurve
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Independently resampling the fifth observation can change a threshold verdict only
-- if the other four split two against two. Enumerate the underlying bits, not ranks.
example (p : ℝ) :
    let E := fun f : ℕ → ℝ => (1-p)*f 0+p*f 1
    let swap := fun n => E fun old => E fun new =>
      if decide (3≤n+old)=decide (3≤n+new) then 0 else 1
    (E fun i => E fun j => E fun k => E fun l => swap (i+j+k+l))=
      2*(Nat.centralBinom 2:ℝ)*(p*(1-p))^3 := by
  intro E swap; norm_num [E,swap,Nat.centralBinom,Nat.choose]; ring
