/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricTwoTailTest
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r q : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1) (lt : r<q) :
    let L := fun n : ℕ => ((1-q)*q^n)/((1-r)*r^n)
    L 1-L 0 < L 2-L 1 := by
  have h := (geometric_two_tail_test (I := Unit) (fun _ => 1) (fun _ => q) (by simp)
    (fun _ => hq) r hr ⟨(),lt⟩).1 (show (0:ℕ)<1 by decide)
  simpa using h
