/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Constrained

/-!
# Tests for the equity-constrained equilibria of the two-type social distancing game

On the models with `r = 1`, `I₀ = 1/2`, `α = 1`, `[u_m, u_M] = [0, 1]`, unit masses,
`G = (1, 2)` and no interaction benefits:

* with `T = 1`, everyone at home (`u = 0`): a point mass in `[0, 1]` is a mixed strategy, the
  costs are `1/2` and `1`, so `V = 1/16`; going out does not change the cost of type `0`, and
  every cost change is nonnegative; so staying home is a generalized Nash equilibrium both for a
  slack bound (`C = 1/8`, Definition 1(i)) and on the boundary `C = V = 1/16` (Definition 1(ii));
  the page's statement gives the Nash equilibrium of Corollary 2;
* with `T = 0` (no epidemic wave): costs do not depend on the actions, so `V = 1/16` for every
  action distribution, every variance change vanishes and every action distribution is variance
  stationary.
-/

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Constrained

open Domains.Biology.Epidemiology.EquityConstrainedDistancing Model

-- The model with `[0, 1]`, unit masses, `G = (1, 2)`, no interaction benefits and horizon `T`.
private noncomputable def model (T : ℝ) (hT : 0 ≤ T) : Model where
  r := 1
  I₀ := 1 / 2
  α := fun _ => 1
  um := 0
  uM := 1
  T := T
  n := fun _ => 1
  G := ![1, 2]
  s := fun _ _ => 0
  r_pos := one_pos
  I₀_pos := by norm_num
  I₀_lt_one := by norm_num
  um_nonneg := le_rfl
  um_le_uM := zero_le_one
  T_nonneg := hT
  n_pos := fun _ => one_pos
  G_pos := by simp
  G_lt := by norm_num
  s_nonneg := fun _ _ => le_rfl

-- The model with horizon `1`.
private noncomputable def M₁ : Model := model 1 zero_le_one

-- The model with horizon `0`.
private noncomputable def M₀ : Model := model 0 le_rfl

-- Everyone staying home.
private noncomputable def home : Fin 2 → Measure ℝ := fun _ => Measure.dirac 0

-- Staying home is an action distribution.
private theorem isActionDistribution_home : M₁.IsActionDistribution home := fun j => by
  refine ⟨by simp [home, M₁, model], ?_⟩
  rw [home, Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simp [M₁, model]) _

-- At home the infection pressure vanishes.
private theorem infectionPressure_home : M₁.infectionPressure home = 0 := by
  simp [infectionPressure, freeInfected, home]

-- At home, type `j` pays `G j / 2` whatever it plays.
private theorem cost_home (j : Fin 2) (u : ℝ) : M₁.cost home j u = M₁.G j / 2 := by
  rw [cost, infectionPressure_home]
  simp [M₁, model]
  ring

/-- A point mass in `[0, 1]` is a mixed strategy. -/
example : M₁.IsMixedStrategy (Measure.dirac (1 / 2)) := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by norm_num [M₁, model]) _

-- At home the cost variance is `1/16`.
private theorem costVariance_home : M₁.costVariance home = 1 / 16 := by
  simp only [costVariance, meanCost, cost_home, home, integral_dirac]
  norm_num [M₁, model]

/-- At home the cost variance is `1/16`. -/
example : M₁.costVariance home = 1 / 16 := costVariance_home

/-- Going out does not change the cost of type `0`. -/
example : M₁.costChange home 0 (Measure.dirac 1) = 0 := by
  simp only [costChange, cost_home]
  simp [home, M₁, model]

-- The profile `(0, 0)` is everyone at home.
private theorem twoPoint_zero_eq : M₁.twoPoint 0 = home := by
  funext j
  simp [twoPoint, home, M₁, model]

-- At home no deviation lowers a cost.
private theorem costChange_home_nonneg :
    ∀ j ν, M₁.IsMixedStrategy ν → 0 ≤ M₁.costChange home j ν := by
  have h := isNashEquilibrium_twoPoint_zero (M := M₁) (by simp [M₁, model])
  rw [twoPoint_zero_eq] at h
  exact (isNashEquilibrium_iff_costChange_nonneg isActionDistribution_home).1 h

/-- Staying home is a generalized Nash equilibrium for the slack bound `1/8`. -/
example : M₁.IsGNE (1 / 8) home :=
  Or.inl ⟨by rw [costVariance_home]; norm_num, costChange_home_nonneg⟩

/-- Staying home is a generalized Nash equilibrium on the boundary `C = V = 1/16`. -/
example : M₁.IsGNE (1 / 16) home :=
  Or.inr ⟨costVariance_home, fun j ν hν hK => absurd (costChange_home_nonneg j ν hν) (not_le.2 hK)⟩

/-- The page's statement gives the Nash equilibrium `(0, 0)` of Corollary 2. -/
example : M₁.IsNashEquilibrium (M₁.twoPoint 0) :=
  (nashEquilibria_costVarianceConstraint M₁).2.2.2.2.1 (by simp [M₁, model])

-- Without an epidemic wave the cost variance of every action distribution is `1/16`.
private theorem costVariance_of_T_zero {μ : Fin 2 → Measure ℝ} (hμ : M₀.IsActionDistribution μ) :
    M₀.costVariance μ = 1 / 16 := by
  have hfin := hμ.isFiniteMeasure
  have hF : M₀.infectionPressure μ = 0 := by simp [infectionPressure, M₀, model]
  have hc : ∀ j, M₀.cost μ j = fun _ => M₀.G j / 2 := by
    intro j
    funext u
    rw [cost, hF]
    simp [M₀, model]
    ring
  simp only [costVariance, meanCost, hc, integral_const, smul_eq_mul, hμ.real_univ]
  norm_num [M₀, model]

/-- Without an epidemic wave every action distribution is variance stationary. -/
example {μ : Fin 2 → Measure ℝ} (hμ : M₀.IsActionDistribution μ) : M₀.IsVarianceStationary μ := by
  refine ⟨0, fun ν hν => ?_⟩
  have := hν.1
  have hconst : HasDerivWithinAt (fun ε => M₀.costVariance (M₀.deviate μ 0 ν ε)) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 / 16 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE (M₀.n_pos 0)] with ε hε
      exact costVariance_of_T_zero (isActionDistribution_deviate hμ hν.2 hε)
    · simp [costVariance_of_T_zero hμ]
  rw [varianceChange, hconst.derivWithin (uniqueDiffWithinAt_Ici 0)]

end DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Constrained
