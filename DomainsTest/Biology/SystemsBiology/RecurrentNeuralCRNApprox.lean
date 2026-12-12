/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RecurrentNeuralCRNApprox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! # Tests for the reduced field and the initial-boundary obstruction -/

@[expose] public section

open RecurrentNeuralCRN Set
open scoped NNReal

example : activation 1 0 = 1 := by
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
    (by norm_num)
  norm_num [activation, hs]

example {n : ℕ} (β : Fin n → ℝ≥0) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reducedField (m := 0) β γ (fun _ ↦ Fin.elim0) Fin.elim0 Fin.elim0 x i = β i := by
  simp [reducedField]

-- The target in the boundary example is a genuine solution in the specified compact box.
example : (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ : ℝ ↦ (2 : ℝ)) 0 (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ (2 : ℝ)) t ∈ Icc 1 2) := by
  exact ⟨fun t _ ↦ (hasDerivAt_const t (2 : ℝ)).hasDerivWithinAt, fun _ _ ↦ by norm_num⟩

-- One nonzero output weight still cannot counteract the basal rate at time zero.
example (x : ℝ → ℝ) (y : ℝ → Fin 1 → ℝ) (hx : x 0 = 2) (hy : y 0 0 = 0)
    (hd : HasDerivWithinAt x (1 + x 0 * (-3 * y 0 0)) (Icc 0 1) 0) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc 1 2 := by
  apply not_confined_of_zero_initial_hidden (fun _ : Fin 1 ↦ -3) hx (y := y)
  · intro j
    simpa only [Subsingleton.elim j 0] using hy
  · simpa only [Fin.sum_univ_one] using hd
