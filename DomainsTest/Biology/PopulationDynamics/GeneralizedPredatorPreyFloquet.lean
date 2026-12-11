/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.GeneralizedPredatorPreyFloquet

/-! Unequal prey and predator scales distinguish the off-diagonal factors in the Jacobian. -/

open GeneralizedPredatorPrey

example : jacobian ![3, 5, 7, 11] ![2, 3, 4, 5] = !![-7, -20; 21, -23] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian]

example : moduliField ![3, 5, 7, 11] ![2, 3, 4, 5] = ![-6, -100, -126, -176] := by
  funext i
  fin_cases i <;> norm_num [moduliField]

-- With unit elasticities this boundary vector is a stationary solution of the moduli equations
-- and has a predator gain–loss imbalance, but its prey predation scale vanishes.
example :
    let b : Fin 4 → ℝ := ![0, 0, 2, 1]
    moduliField b 1 = 0 ∧ b 2 ≠ b 3 ∧ ¬ (∀ i, b i ≠ 0) := by
  intro b
  refine ⟨?_, by norm_num [b], fun h ↦ h 1 rfl⟩
  funext i
  fin_cases i <;> norm_num [b, moduliField]

-- The obstruction can discard this candidate even if every imbalanced periodic solution
-- passes through it: the required nonzero predation scale contradicts its value at time zero.
example {T : ℝ} {e : ℝ → Fin 4 → ℝ}
    (h : ∀ b : ℝ → Fin 4 → ℝ, Function.Periodic b T →
      (∀ t, HasDerivAt b (moduliField (b t) (e t)) t) →
      (∃ t, b t 0 ≠ b t 1 ∨ b t 2 ≠ b t 3) → b 0 = ![0, 0, 2, 1]) :
    ¬ ∃ (r : Rates) (p : ℝ → ℝ × ℝ), r.IsOrbit p ∧ Function.Periodic p T ∧
      (∃ t, p t ≠ p 0) ∧ ∀ t, r.Admissible (p t) ∧ r.Regular (p t) ∧ r.elasticity (p t) = e t := by
  apply no_orbit_of_no_periodic_scales
  rintro ⟨b, hper, hn, hd, hi⟩
  exact hn 0 1 (congrFun (h b hper hd hi) 1)

-- Normalizing the Lotka–Volterra field at (2,3) fixes the reference orbit at unit densities.
example : (Rates.mk id (fun z ↦ z.1 * z.2) id).normalizedField (2, 3) (1, 1) = 0 := by
  funext i
  fin_cases i <;> norm_num [Rates.normalizedField, Rates.scale]

-- A constant scale of two and elasticity of three contribute four, not six.
example : alignment (by norm_num : (0 : ℝ) < 5) (fun _ ↦ 2) (fun _ ↦ 3) = 4 := by
  rw [(alignment_formulas _ continuous_const continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl)).1]
  norm_num
