/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TransposeListMeanRankStability
public meta import CSLibExt.Algorithms.Lean.Probability.TransposeListMeanRankStability

import Mathlib.Tactic
open RankTilt
example : mass (fun _ : Fin 2 => 0) 0 (Equiv.refl _) = 1 := by simp [mass]
example (u : Fin 2 → ℝ) : mass u 0 (Equiv.refl _)=mass u 0 (Equiv.swap 0 1) ↔ u 0=u 1 := by
  simp [mass,Fin.sum_univ_two,eq_comm]
