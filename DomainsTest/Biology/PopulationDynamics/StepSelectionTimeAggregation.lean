/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.StepSelectionTimeAggregation

@[expose] public section

open StepSelection ProbabilityTheory

-- Even an affine replacement with a freely chosen intercept and variance cannot close the family.
example (v : NNReal) (hv : v ≠ 0) (a b : ℝ) :
    ¬ ∀ y > 0, ∀ x > 0, successive (step (fun z : ℝ => max z 0) 1) 1 y x =
      step (fun z => if 0 < z then a * z + b else 0) v y x := by
  intro h
  exact positive_half_line_not_closed ⟨v, _, hv, h⟩

-- Opposite sides of the affine zero: this is a signed density.
example : step (fun x => x) 1 1 (-1) < 0 := by
  simp [step, normalizer, integral_id_gaussianReal, gaussianPDFReal_pos 1 1 (-1) one_ne_zero]

-- Three steps with a nonconstant, strictly positive habitat weight.
example (y x : ℝ) : successive (step (fun z => 2 * Real.exp (z + 3)) 1) 2 y x =
    step (fun z => 2 * Real.exp (z + 3)) 3 y x := by
  have h := exponential_aggregation (C := 2) (by norm_num) 1 3 (σ := 1) one_ne_zero 2 y x
  norm_num [mul_pow, NNReal.sq_sqrt] at h
  exact h

-- A smooth unbounded weight tests that the general result needs only a lower weight bound.
example : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ τ : NNReal, 0 < τ → (τ : ℝ) < ε → ∀ y x : ℝ,
    |successive (step (fun z => z ^ 2 + 1) τ) 1 y x /
      step (fun z => z ^ 2 + 1) (2 * τ) y x - 1| ≤ C * τ := by
  have hw : deriv (fun z : ℝ => z ^ 2 + 1) = fun z => 2 * z := by
    ext z
    simp
  simpa only [one_mul, mul_pow, NNReal.sq_sqrt] using
    two_step_asymptotic_robustness (w := fun z => z ^ 2 + 1) (by fun_prop)
      (by rw [hw]; fun_prop) (M := 2) (L := 1) (by intro t; rw [hw]; simp)
      (by norm_num) (by intro z; nlinarith [sq_nonneg z]) (ω := 1) one_pos
