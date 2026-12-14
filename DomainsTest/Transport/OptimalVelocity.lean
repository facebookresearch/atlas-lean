/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

import Domains.Transport.OptimalVelocity

/-!
# Optimal Velocity field checks

Focused checks for `Domains.Transport.OptimalVelocity`: the field vanishes at a uniform state,
and its headway components sum to zero, for three vehicles.

These are elaboration and non-vacuity checks, not new results.
-/

open MathlibExt.Analysis.ODE.OptimalVelocityWanted

/-- The field vanishes at a uniform state `(h, V h)`. -/
example (N : ℕ) (α h : ℝ) (V : ℝ → ℝ) : ovField N α V (fun _ => h, fun _ => V h) = 0 := by
  ext i <;> simp [ovField]

/-- Three vehicles at headway `2` with `V = id` and speed `2`. -/
example : ovField 3 1 id (fun _ => 2, fun _ => 2) = 0 := by
  ext i <;> simp [ovField]

/-- For three vehicles, the headway components of the field sum to zero. -/
example (α : ℝ) (V : ℝ → ℝ) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∑ i, (ovField 3 α V z).1 i = 0 := by
  simp only [ovField, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]
