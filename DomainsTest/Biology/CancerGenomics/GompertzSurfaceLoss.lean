/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GompertzSurfaceLoss
import Mathlib.Tactic.NormNum

/-!
# Boundary tests for Gompertz growth with surface loss

At `V = 1`, choosing `K = exp c`, `loss = c` and `r = 1` gives explicit equilibria on either
side of the cutoff and at equality. The jump tests use exact rational inputs and outputs.
-/

public section

open Domains.Biology.CancerGenomics.GompertzSurfaceLoss

namespace DomainsTest.Biology.CancerGenomics.GompertzSurfaceLoss

-- The boundary equilibrium cannot be canceled. At capacity the growth term vanishes,
-- but the loss term does not. The non-unit volume also checks the surface exponent.
example : growth 1 8 3 0 = 0 := by norm_num [growth, Real.zero_rpow]

example : growth 1 8 3 8 = -12 := by
  have hpow : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    calc
      (8 : ℝ) ^ (2 / 3 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ ((3 : ℝ) * (2 / 3 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = 4 := by norm_num
  norm_num [growth, hpow]

private theorem stationary (c : ℝ) : growth 1 (Real.exp c) c 1 = 0 := by
  simp [growth]

private theorem slope (c : ℝ) : deriv (growth 1 (Real.exp c) c) 1 = c / 3 - 1 := by
  have hd := (equilibrium_linearization (Real.exp_pos c) zero_lt_one (stationary c)).1.deriv
  simpa [sub_eq_add_neg, add_comm] using hd

-- The equilibrium equation and the fixed-point equation are different, but their solutions
-- can coincide for particular parameters.
example : growth 1 (Real.exp 1) 1 1 = 0 ∧ resection (1 / 2) (1 / 2) 1 = 1 :=
  ⟨stationary 1, by norm_num [resection]⟩

-- Negative, zero and positive slopes; equality at K exp(-3) must not count as decay.
example : deriv (growth 1 (Real.exp 1) 1) 1 = -2 / 3 := by rw [slope]; norm_num

/-- A positive root exactly at the cutoff has zero linearized rate. -/
theorem atCutoff :
    Real.exp 3 * Real.exp (-3) = 1 ∧ deriv (growth 1 (Real.exp 3) 3) 1 = 0 := by
  rw [← Real.exp_add, slope]; norm_num

example : deriv (growth 1 (Real.exp 4) 4) 1 = 1 / 3 := by rw [slope]; norm_num

-- The linearized trajectory through any perturbation at the cutoff is constant; the
-- statement needs no derivative from the left of the jump or at the terminal time.
example {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} (hc : ContinuousOn x (Set.Icc a b))
    (hx : ∀ t ∈ Set.Ico a b, HasDerivWithinAt x 0 (Set.Ici t) t) : x b = x a := by
  apply (linearized_perturbation (Real.exp_pos 3) zero_lt_one (stationary 3) hab hc ?_).trans
  · norm_num
  · simpa [slope] using hx

-- At efficiency 1/2 and residual 1 the fixed point is 2, not the residual 1.
example : resection (1 / 2) 1 0 = 1 ∧ resection (1 / 2) 1 1 = 3 / 2 ∧
    resection (1 / 2) 1 2 = 2 ∧ resection (1 / 2) 1 4 = 3 := by norm_num [resection]

-- Exact distance ratio for two distinct inputs (rules out a smaller Lipschitz constant).
example : dist (resection (2 / 3) 2 7) (resection (2 / 3) 2 1) = 2 := by
  rw [resection_dist (by norm_num)]; norm_num [Real.dist_eq]

-- At zero efficiency the extension is a translation, not a strict contraction; at one
-- it is the constant residual map. Neither is an interior model efficiency.
example : resection 0 2 3 = 5 ∧ resection 1 2 3 = 2 := by norm_num [resection]

end DomainsTest.Biology.CancerGenomics.GompertzSurfaceLoss
