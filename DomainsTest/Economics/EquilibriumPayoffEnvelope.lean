/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.EquilibriumPayoffEnvelope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the envelope formula for the equilibrium payoff

* A linear allocation, `U(e, ê) = e ê` with `P(ê) = ê² / 2`: truth-telling is optimal, the
  equilibrium payoff is `e² / 2`, and the theorem gives `e² / 2 = ∫_0^e y dy`, also when the
  marginal payoff is changed on a null set.
* A posted price `1/2`, `U(e, ê) = e x(ê)` and `P(ê) = x(ê) / 2` with `x(ê) = 1` for `ê ≥ 1/2` and
  `0` otherwise: the equilibrium payoff `max(e - 1/2, 0)` has a kink at `1/2`, and the theorem gives
  it as the integral of the allocation.
-/

@[expose] public section

open MeasureTheory Set Domains.Economics.EquilibriumPayoffEnvelope

namespace DomainsTest.Economics.EquilibriumPayoffEnvelope

-- Truth-telling is optimal for `U(e, ê) = e ê` and `P(ê) = ê² / 2`.
theorem linear_ic : ∀ e ∈ Icc (0 : ℝ) 1, ∀ ê ∈ Icc (0 : ℝ) 1,
    (fun e ê : ℝ => e * ê) e ê - (fun ê : ℝ => ê ^ 2 / 2) ê ≤
      (fun e ê : ℝ => e * ê) e e - (fun ê : ℝ => ê ^ 2 / 2) e := by
  intro e _ ê _
  nlinarith [sq_nonneg (e - ê)]

-- The equilibrium payoff `e² - e² / 2` is `1`-Lipschitz on `[0, 1]`.
theorem linear_lipschitz :
    LipschitzOnWith 1 (fun e : ℝ => e * e - e ^ 2 / 2) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have hfac : x * x - x ^ 2 / 2 - (y * y - y ^ 2 / 2) = (x - y) * ((x + y) / 2) := by ring
  have hle : |(x + y) / 2| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  rw [hfac, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hle

/-- With a linear allocation the equilibrium payoff `e² / 2` is the integral of the marginal
payoff `y ↦ y`. -/
example (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1) :
    e * e - e ^ 2 / 2 = (0 * 0 - 0 ^ 2 / 2) + ∫ y in (0 : ℝ)..e, y :=
  (equilibriumPayoff_eq_initial_add_integral (fun e ê => e * ê) (fun ê => ê ^ 2 / 2) linear_ic
    linear_lipschitz (N := ∅) measure_empty (fun e => e)
    (fun e _ => (hasDerivAt_mul_const e).hasDerivWithinAt)).2 e he

/-- The marginal payoff may take any value on a null set: here `37` at `1/2`. -/
example (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1) :
    e * e - e ^ 2 / 2 = (0 * 0 - 0 ^ 2 / 2) + ∫ y in (0 : ℝ)..e, if y = 1 / 2 then 37 else y := by
  refine (equilibriumPayoff_eq_initial_add_integral (fun e ê => e * ê) (fun ê => ê ^ 2 / 2)
    linear_ic linear_lipschitz (N := {1 / 2}) (measure_singleton _)
    (fun y => if y = 1 / 2 then 37 else y) (fun e he' => ?_)).2 e he
  have hne : e ≠ 1 / 2 := he'.2
  simp only [hne, ite_false]
  exact (hasDerivAt_mul_const e).hasDerivWithinAt

/-- The integral in the linear example is `e² / 2`, as the theorem's identity requires. -/
example (e : ℝ) : ∫ y in (0 : ℝ)..e, y = e * e - e ^ 2 / 2 - (0 * 0 - 0 ^ 2 / 2) := by
  rw [integral_id]
  ring

/-- The allocation of a posted price `1/2`. -/
noncomputable def postedAlloc (ê : ℝ) : ℝ := if 1 / 2 ≤ ê then 1 else 0

-- Truth-telling is optimal under the posted price.
theorem posted_ic : ∀ e ∈ Icc (0 : ℝ) 1, ∀ ê ∈ Icc (0 : ℝ) 1,
    (fun e ê : ℝ => e * postedAlloc ê) e ê - (fun ê : ℝ => postedAlloc ê / 2) ê ≤
      (fun e ê : ℝ => e * postedAlloc ê) e e - (fun ê : ℝ => postedAlloc ê / 2) e := by
  intro e _ ê _
  simp only [postedAlloc]
  split_ifs <;> linarith

-- The equilibrium payoff under the posted price is `1`-Lipschitz on `[0, 1]`.
theorem posted_lipschitz :
    LipschitzOnWith 1 (fun e : ℝ => e * postedAlloc e - postedAlloc e / 2) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  simp only [postedAlloc]
  split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (x - y) <;> linarith

/-- Under the posted price the equilibrium payoff, which has a kink at `1/2`, is the integral of
the allocation. -/
example (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1) :
    e * postedAlloc e - postedAlloc e / 2 =
      (0 * postedAlloc 0 - postedAlloc 0 / 2) + ∫ y in (0 : ℝ)..e, postedAlloc y :=
  (equilibriumPayoff_eq_initial_add_integral (fun e ê => e * postedAlloc ê)
    (fun ê => postedAlloc ê / 2) posted_ic posted_lipschitz (N := ∅) measure_empty postedAlloc
    (fun e _ => (hasDerivAt_mul_const (postedAlloc e)).hasDerivWithinAt)).2 e he

end DomainsTest.Economics.EquilibriumPayoffEnvelope
