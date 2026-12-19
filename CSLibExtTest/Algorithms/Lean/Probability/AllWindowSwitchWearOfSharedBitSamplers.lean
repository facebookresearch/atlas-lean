/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.AllWindowSwitchWearOfSharedBitSamplers
public meta import CSLibExt.Algorithms.Lean.Probability.AllWindowSwitchWearOfSharedBitSamplers

import Mathlib.Tactic
open SwitchWear Finset

private def nested (t : ℕ) : Finset (Fin 2) := if t % 2 = 0 then ∅ else {0}
private def spread (t : ℕ) : Finset (Fin 2) := if t % 2 = 0 then ∅ else {Fin.ofNat 2 (t / 2)}
example : bill nested 0 3 2 = 1 ∧ bill spread 0 3 2 = 0 := by decide +kernel
