/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.IdleAndSoloContentionInverse
public meta import CSLibExt.Algorithms.Lean.Probability.IdleAndSoloContentionInverse

open SoloSlot
private noncomputable def certain (b : Bool) : ℝ := if b then 0 else 1/3
private theorem others (b : Bool) : Finset.univ.erase b={!b} := by cases b <;> decide
example : idle certain=0 := by simp [idle,certain]
example : solo certain true=1/3 := by rw [solo,others]; simp [certain]
example : solo certain false=0 := by rw [solo,others]; simp [certain]
