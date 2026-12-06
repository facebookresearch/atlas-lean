/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Constrained
import Mathlib.Analysis.Calculus.Deriv.Pow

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
  stationary;
* with `T = 0` and unit interaction benefits, everyone playing `1/2` is not variance stationary:
  type `0` moving to `1/4`, or type `1` moving to `3/4`, lowers the cost variance at rate `1/32`
  (the variance along the deviation is `1/16 - ε/32 - ε²/64 ± …`);
* with `T = 0` and `s 1 1 = 2` the only interaction benefit, the profile with type `0` at `0` and
  type `1` at `3/4` is a generalized Nash equilibrium on the boundary `C = V = 25/256` in which
  type `1` has cost-reducing deviations (to actions above `3/4`), each raising the variance.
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

-- The model with no epidemic wave and unit interaction benefits.
private noncomputable def Ms : Model where
  r := 1
  I₀ := 1 / 2
  α := fun _ => 1
  um := 0
  uM := 1
  T := 0
  n := fun _ => 1
  G := ![1, 2]
  s := fun _ _ => 1
  r_pos := one_pos
  I₀_pos := by norm_num
  I₀_lt_one := by norm_num
  um_nonneg := le_rfl
  um_le_uM := zero_le_one
  T_nonneg := le_rfl
  n_pos := fun _ => one_pos
  G_pos := by simp
  G_lt := by norm_num
  s_nonneg := fun _ _ => zero_le_one

-- Everyone playing `1/2`.
private noncomputable def half : Fin 2 → Measure ℝ := fun _ => Measure.dirac (1 / 2)

-- Without an epidemic wave every cost is `G j / 2 - u (ū 0 + ū 1)`.
private theorem cost_Ms (μ : Fin 2 → Measure ℝ) (j : Fin 2) (u : ℝ) :
    Ms.cost μ j u = Ms.G j / 2 - u * (Ms.meanAction μ 0 + Ms.meanAction μ 1) := by
  have hF : Ms.infectionPressure μ = 0 := by simp [infectionPressure, Ms]
  rw [cost, hF]
  simp [Ms]
  ring

-- The integral against `a δ_x + b δ_y`.
private theorem integral_pair (f : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    ∫ u, f u ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) =
      a * f x + b * f y := by
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

-- A point mass in `[0, 1]` is a mixed strategy of `Ms`.
private theorem isMixedStrategy_dirac_Ms {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Ms.IsMixedStrategy (Measure.dirac v) := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simpa [Ms] using hv) _

-- If the variance along a deviation is the polynomial `V0 + V1 ε + V2 ε² + V3 ε³ + V4 ε⁴` on
-- `[0, 1]`, the variance change is `V1`.
private theorem varianceChange_of_poly {M : Model} {μ : Fin 2 → Measure ℝ} {j : Fin 2}
    {ν : Measure ℝ} {V0 V1 V2 V3 V4 : ℝ}
    (hpoly : ∀ ε ∈ Icc (0 : ℝ) 1, M.costVariance (M.deviate μ j ν ε) =
      V0 + V1 * ε + V2 * ε ^ 2 + V3 * ε ^ 3 + V4 * ε ^ 4) :
    M.varianceChange μ j ν = V1 := by
  have hp : HasDerivAt (fun ε : ℝ => V0 + V1 * ε + V2 * ε ^ 2 + V3 * ε ^ 3 + V4 * ε ^ 4) V1 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).const_mul V1
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul V2
    have h3 := (hasDerivAt_pow 3 (0 : ℝ)).const_mul V3
    have h4 := (hasDerivAt_pow 4 (0 : ℝ)).const_mul V4
    convert (((((hasDerivAt_const (0 : ℝ) V0).add h1).add h2).add h3).add h4) using 1
    · funext ε
      rfl
    · norm_num
  have hd : HasDerivWithinAt (fun ε => M.costVariance (M.deviate μ j ν ε)) V1 (Ici 0) 0 := by
    refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hpoly 0 ⟨le_rfl, zero_le_one⟩)
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with ε hε using hpoly ε hε
  exact hd.derivWithin (uniqueDiffWithinAt_Ici 0)

-- Type `0` moving to `1/4` lowers the variance at rate `1/32`.
private theorem varianceChange_half_zero :
    Ms.varianceChange half 0 (Measure.dirac (1 / 4)) = -1 / 32 := by
  refine varianceChange_of_poly (V0 := 1 / 16) (V2 := -1 / 64) (V3 := 5 / 512) (V4 := -1 / 1024)
    fun ε hε => ?_
  have hε1 : 0 ≤ 1 - ε := by linarith [hε.2]
  have hdev0 : Ms.deviate half 0 (Measure.dirac (1 / 4)) ε 0 =
      ENNReal.ofReal (1 - ε) • Measure.dirac (1 / 2) +
        ENNReal.ofReal ε • Measure.dirac (1 / 4) := by
    simp [half, Ms]
  have hdev1 : Ms.deviate half 0 (Measure.dirac (1 / 4)) ε 1 = Measure.dirac (1 / 2) :=
    deviate_of_ne (by decide) ε
  have hm0 : Ms.meanAction (Ms.deviate half 0 (Measure.dirac (1 / 4)) ε) 0 = 1 / 2 - ε / 4 := by
    rw [meanAction, hdev0, integral_pair (fun u => u) hε1 hε.1]
    simp [Ms]
    ring
  have hm1 : Ms.meanAction (Ms.deviate half 0 (Measure.dirac (1 / 4)) ε) 1 = 1 / 2 := by
    rw [meanAction, hdev1, integral_dirac]
    simp [Ms]
  simp only [costVariance, meanCost, hdev0, hdev1, integral_pair _ hε1 hε.1, integral_dirac,
    cost_Ms, hm0, hm1]
  simp [Ms]
  ring

-- Type `1` moving to `3/4` lowers the variance at rate `1/32`.
private theorem varianceChange_half_one :
    Ms.varianceChange half 1 (Measure.dirac (3 / 4)) = -1 / 32 := by
  refine varianceChange_of_poly (V0 := 1 / 16) (V2 := -1 / 64) (V3 := -3 / 512) (V4 := -1 / 1024)
    fun ε hε => ?_
  have hε1 : 0 ≤ 1 - ε := by linarith [hε.2]
  have hdev1 : Ms.deviate half 1 (Measure.dirac (3 / 4)) ε 1 =
      ENNReal.ofReal (1 - ε) • Measure.dirac (1 / 2) +
        ENNReal.ofReal ε • Measure.dirac (3 / 4) := by
    simp [half, Ms]
  have hdev0 : Ms.deviate half 1 (Measure.dirac (3 / 4)) ε 0 = Measure.dirac (1 / 2) :=
    deviate_of_ne (by decide) ε
  have hm1 : Ms.meanAction (Ms.deviate half 1 (Measure.dirac (3 / 4)) ε) 1 = 1 / 2 + ε / 4 := by
    rw [meanAction, hdev1, integral_pair (fun u => u) hε1 hε.1]
    simp [Ms]
    ring
  have hm0 : Ms.meanAction (Ms.deviate half 1 (Measure.dirac (3 / 4)) ε) 0 = 1 / 2 := by
    rw [meanAction, hdev0, integral_dirac]
    simp [Ms]
  simp only [costVariance, meanCost, hdev0, hdev1, integral_pair _ hε1 hε.1, integral_dirac,
    cost_Ms, hm0, hm1]
  simp [Ms]
  ring

/-- With `T = 0` and unit interaction benefits, everyone playing `1/2` is not variance stationary:
each type has a deviation that lowers the cost variance. -/
example : ¬ Ms.IsVarianceStationary half := by
  rintro ⟨j, hj⟩
  match j, hj with
  | 0, hj =>
    have := hj _ (isMixedStrategy_dirac_Ms ⟨by norm_num, by norm_num⟩ : Ms.IsMixedStrategy
      (Measure.dirac (1 / 4)))
    rw [varianceChange_half_zero] at this
    norm_num at this
  | 1, hj =>
    have := hj _ (isMixedStrategy_dirac_Ms ⟨by norm_num, by norm_num⟩ : Ms.IsMixedStrategy
      (Measure.dirac (3 / 4)))
    rw [varianceChange_half_one] at this
    norm_num at this


-- The model with no epidemic wave in which only the vulnerable value interaction (`s 1 1 = 2`).
private noncomputable def Mb : Model where
  r := 1
  I₀ := 1 / 2
  α := fun _ => 1
  um := 0
  uM := 1
  T := 0
  n := fun _ => 1
  G := ![1, 2]
  s := ![![0, 0], ![0, 2]]
  r_pos := one_pos
  I₀_pos := by norm_num
  I₀_lt_one := by norm_num
  um_nonneg := le_rfl
  um_le_uM := zero_le_one
  T_nonneg := le_rfl
  n_pos := fun _ => one_pos
  G_pos := by simp
  G_lt := by norm_num
  s_nonneg := by
    intro j l
    fin_cases j <;> fin_cases l <;> simp

-- Type `0` at `0` and type `1` at `3/4`.
private noncomputable def prof : Fin 2 → Measure ℝ := ![Measure.dirac 0, Measure.dirac (3 / 4)]

-- A point mass in `[0, 1]` is a mixed strategy of `Mb`.
private theorem isMixedStrategy_dirac_Mb {v : ℝ} (hv : v ∈ Icc Mb.um Mb.uM) :
    Mb.IsMixedStrategy (Measure.dirac v) := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simpa using hv) _

-- The profile is an action distribution.
private theorem isActionDistribution_prof : Mb.IsActionDistribution prof := by
  rw [IsActionDistribution, Fin.forall_fin_two]
  refine ⟨⟨by simp [prof, Mb], (isMixedStrategy_dirac_Mb ⟨le_rfl, by simp [Mb]⟩).2⟩,
    ⟨by simp [prof, Mb], (isMixedStrategy_dirac_Mb ⟨by norm_num [Mb], by norm_num [Mb]⟩).2⟩⟩

-- Without an epidemic wave, type `0` pays `1/2` and type `1` pays `1 - 2 u ū 1`.
private theorem cost_Mb_zero (μ : Fin 2 → Measure ℝ) (u : ℝ) : Mb.cost μ 0 u = 1 / 2 := by
  have hF : Mb.infectionPressure μ = 0 := by simp [infectionPressure, Mb]
  rw [cost, hF]
  simp [Mb]

private theorem cost_Mb_one (μ : Fin 2 → Measure ℝ) (u : ℝ) :
    Mb.cost μ 1 u = 1 - u * (2 * Mb.meanAction μ 1) := by
  have hF : Mb.infectionPressure μ = 0 := by simp [infectionPressure, Mb]
  rw [cost, hF]
  simp [Mb]
  ring

-- The cost variance of the profile is `25/256`.
private theorem costVariance_prof : Mb.costVariance prof = 25 / 256 := by
  have hm1 : Mb.meanAction prof 1 = 3 / 4 := by simp [meanAction, prof, Mb]
  simp only [costVariance, meanCost, cost_Mb_zero, cost_Mb_one, hm1]
  simp [prof, Mb]
  norm_num

-- Type `1` moving to `u`: the variance along the deviation is a polynomial in `ε`.
private theorem varianceChange_prof_dirac (u : ℝ) :
    Mb.varianceChange prof 1 (Measure.dirac u) = 9 / 8 * u ^ 2 - 3 / 4 * u - 9 / 128 := by
  refine varianceChange_of_poly (V0 := 25 / 256) (V2 := -9 / 32 + 39 / 16 * u - 5 * u ^ 2 +
    3 * u ^ 3) (V3 := 81 / 128 - 27 / 8 * u + 27 / 4 * u ^ 2 - 6 * u ^ 3 + 2 * u ^ 4)
    (V4 := -81 / 256 + 27 / 16 * u - 27 / 8 * u ^ 2 + 3 * u ^ 3 - u ^ 4) fun ε hε => ?_
  have hε1 : 0 ≤ 1 - ε := by linarith [hε.2]
  have hdev1 : Mb.deviate prof 1 (Measure.dirac u) ε 1 =
      ENNReal.ofReal (1 - ε) • Measure.dirac (3 / 4) + ENNReal.ofReal ε • Measure.dirac u := by
    simp [prof, Mb]
  have hdev0 : Mb.deviate prof 1 (Measure.dirac u) ε 0 = Measure.dirac 0 := by
    rw [deviate_of_ne (by decide) ε]
    simp [prof]
  have hm1 : Mb.meanAction (Mb.deviate prof 1 (Measure.dirac u) ε) 1 =
      (1 - ε) * (3 / 4) + ε * u := by
    rw [meanAction, hdev1, integral_pair (fun u => u) hε1 hε.1]
    simp [Mb]
  simp only [costVariance, meanCost, hdev0, hdev1, integral_pair _ hε1 hε.1, integral_dirac,
    cost_Mb_zero, cost_Mb_one, hm1]
  simp [Mb]
  ring

-- A mixed deviation of type `1` changes the variance by the average of the point-mass changes.
private theorem varianceChange_prof {ν : Measure ℝ} (hν : Mb.IsMixedStrategy ν) :
    Mb.varianceChange prof 1 ν = ∫ u, (9 / 8 * u ^ 2 - 3 / 4 * u - 9 / 128) ∂ν := by
  have := hν.1
  obtain ⟨f, hfc, hf⟩ := exists_hasDerivWithinAt_costVariance isActionDistribution_prof 1
  have hvc : ∀ ν', Mb.IsMixedStrategy ν' →
      Mb.varianceChange prof 1 ν' = ∫ u, f u ∂ν' - (∫ u, f u ∂prof 1) / Mb.n 1 :=
    fun ν' hν' => (hf ν' hν').derivWithin (uniqueDiffWithinAt_Ici 0)
  have hae : (fun u => 9 / 8 * u ^ 2 - 3 / 4 * u - 9 / 128) =ᵐ[ν]
      fun u => f u - (∫ u, f u ∂prof 1) / Mb.n 1 := by
    filter_upwards [ae_mem_Icc hν.2] with u hu
    rw [← varianceChange_prof_dirac, hvc _ (isMixedStrategy_dirac_Mb hu), integral_dirac]
  rw [integral_congr_ae hae, integral_sub (integrable_of_continuousOn hν.2 hfc.continuousOn
    hfc.measurable) (integrable_const _), integral_const, hvc ν hν]
  simp

/-- On the boundary `C = V = 25/256`, the profile with type `0` at `0` and type `1` at `3/4` is a
generalized Nash equilibrium in which a deviation lowers a cost: moving type `1` to `1` costs
`3/8` less, and every cost-reducing deviation raises the variance. -/
example : Mb.IsGNE (25 / 256) prof ∧ Mb.costChange prof 1 (Measure.dirac 1) < 0 := by
  have hm1 : Mb.meanAction prof 1 = 3 / 4 := by simp [meanAction, prof, Mb]
  have hJ1 : ∫ u, Mb.cost prof 1 u ∂prof 1 = -1 / 8 := by
    simp only [cost_Mb_one, hm1]
    simp [prof]
    norm_num
  refine ⟨Or.inr ⟨costVariance_prof, fun j ν hν hK => ?_⟩, ?_⟩
  · have := hν.1
    have hid : Integrable (fun u : ℝ => u) ν :=
      integrable_of_continuousOn hν.2 continuousOn_id measurable_id
    match j, hK with
    | 0, hK =>
      simp only [costChange, cost_Mb_zero] at hK
      simp [prof, Mb] at hK
    | 1, hK =>
      -- the deviation lowers the cost iff its mean exceeds `3/4`
      have hK' : Mb.costChange prof 1 ν = 9 / 8 - 3 / 2 * ∫ u, u ∂ν := by
        rw [costChange, hJ1]
        simp only [cost_Mb_one, hm1]
        rw [integral_sub (integrable_const _) (hid.mul_const _), integral_const, integral_mul_const]
        simp [Mb]
        ring
      rw [hK'] at hK
      rw [varianceChange_prof hν]
      have hpoly : Integrable (fun u : ℝ => 9 / 8 * u ^ 2 - 3 / 4 * u - 9 / 128) ν :=
        integrable_of_continuousOn hν.2 (by fun_prop) (by fun_prop)
      have hlin : Integrable (fun u : ℝ => 15 / 16 * (u - 3 / 4)) ν :=
        integrable_of_continuousOn hν.2 (by fun_prop) (by fun_prop)
      have hle : ∫ u, 15 / 16 * (u - 3 / 4) ∂ν ≤ ∫ u, (9 / 8 * u ^ 2 - 3 / 4 * u - 9 / 128) ∂ν :=
        integral_mono hlin hpoly fun u => by nlinarith [sq_nonneg (u - 3 / 4)]
      have hval : ∫ u, 15 / 16 * (u - 3 / 4) ∂ν = 15 / 16 * ((∫ u, u ∂ν) - 3 / 4) := by
        rw [integral_const_mul, integral_sub hid (integrable_const _), integral_const]
        simp
      linarith
  · rw [costChange, hJ1, integral_dirac, cost_Mb_one, hm1]
    simp [Mb]
    norm_num


end DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Constrained
