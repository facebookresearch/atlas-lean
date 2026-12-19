/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MajorityBitRelativeDecisionLoss
import Mathlib.Tactic

-- Count outcome words from three independent four-ticket voters under both states.
-- Compare a decision based on the whole observed tally with one using only its side.
private def votes (i : ℕ) (truth : Bool) := ((List.range 3).filter fun j =>
  let ticket := i/4^j%4
  if truth then ticket<3 else ticket=3).length
private def risk (major : Bool) (z : ℕ) := ((List.range 4).map fun bin =>
  let readout := fun i h => if major then (if 2≤votes i h then 1 else 0) else votes i h
  let count := fun h => ((List.range 64).filter fun i => readout i h=bin).length
  min (z*count true) ((64-z)*count false)).sum

example : risk true 32=risk false 32 ∧ risk true 10=640 ∧ risk false 10=424 := by decide
