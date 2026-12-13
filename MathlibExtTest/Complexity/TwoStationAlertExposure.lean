/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoStationAlertExposure
import Mathlib.Tactic

open Finset

-- Count actual readiness masks, omitting only the all-miss mask at each station.
private def gets (n hit miss : ℕ) : ℕ := ∑ s∈range (2^n),if s=0 then 0 else
  ∏ i∈range n,if s.testBit i then hit else miss
private def alerts (j hit miss : ℕ) := gets (3-j) hit miss*gets (3+j) hit miss

example :
    let trueCount := fun j => (alerts j 3 1 : ℤ)
    let falseCount := fun j => (64*alerts j 1 1 : ℤ)
    let fixed := fun j => 3*trueCount j-2*falseCount j
    let common := fun j => 3*(3*4096+falseCount j)-4*trueCount j
    fixed 0<fixed 1 ∧ fixed 2<fixed 1 ∧ common 1<common 0 ∧ common 1<common 2 := by decide
