/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour

/-!
# Tests for the stochastic free-boundary tumour model

Concrete values of the reaction terms, velocities, clipping operators and Itô corrections; a
witness that the hypotheses of the deferred optimal-control theorem hold for the rates of the
source's numerical example with nonzero noise; and a witness that the pathwise state, adjoint and
projection conditions are jointly satisfiable.
-/

open MeasureTheory Set Real

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.StochasticFreeBoundaryTumour

open Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour

noncomputable section

/-! ## Clipping and the projection formulas -/

example : clip 0 1 2 = 1 := clip_of_gt (by norm_num) (by norm_num)
example : clip 0 1 (-1) = 0 := clip_of_lt (by norm_num)
example : clip 0 1 (1 / 2) = 1 / 2 := clip_of_mem ⟨by norm_num, by norm_num⟩
example : clip (-5) 0 (-4) = -4 := clip_of_mem ⟨by norm_num, by norm_num⟩

/-- The clipping is the unique point satisfying the normal-cone condition: `1` for `x = 3` on
`[0, 1]`. -/
example : (1 : ℝ) = clip 0 1 3 :=
  eq_clip_of_variational ⟨by norm_num, le_rfl⟩ fun y hy => by nlinarith [hy.1, hy.2]

/-- A point of the interval that is not the projection violates the normal-cone condition. -/
example : ¬ ∀ y ∈ Icc (0 : ℝ) 1, (3 - (1 / 2 : ℝ)) * (y - 1 / 2) ≤ 0 := by
  intro h
  have := h 1 ⟨by norm_num, le_rfl⟩
  norm_num at this

example : |clip 0 1 5 - clip 0 1 (-5)| ≤ |(5 : ℝ) - (-5)| := abs_clip_sub_clip_le 0 1 5 (-5)

/-! ## Reaction terms of the source's example -/

/-- The rates of the numerical example of the source (Section 6), with unit consumption rates,
dead-cell removal rate `1` and total density `3`. -/
def exampleRates : Rates where
  K₁ := fun _ => 1
  K₂ := fun _ => 1
  K₃ := fun _ => 1
  K₄ := fun _ => 1
  KA := fun c => 13 - c
  KB := fun c => 15 * c
  KD := fun c => 13 - c
  KP := fun c => c
  KQ := fun c => 15 - c
  G₁ := fun w => 7 * w
  G₂ := fun w => 3 * w
  KR := 1
  N := 3
  N_pos := by norm_num

/-- `h(1, 1, 1) = (15 - 1) / 3`. -/
example : exampleRates.volumeSource 1 1 1 = 14 / 3 := by
  norm_num [Rates.volumeSource, exampleRates]

/-- The growth terms do not balance when `p + q + a = 2 ≠ N = 3`: their sum is
`η² h (N - 2) = 14 / 3`. -/
example : exampleRates.proliferatingGrowth 1 1 0 1 1 0 + exampleRates.quiescentGrowth 1 1 0 1 1 0 +
    exampleRates.deadGrowth 1 1 0 1 1 0 = 5 := by
  rw [Rates.growth_sum]
  norm_num [Rates.volumeSource, exampleRates]

/-- At total density `N = 3` the growth terms balance. -/
example : exampleRates.proliferatingGrowth 2 1 1 1 1 1 + exampleRates.quiescentGrowth 2 1 1 1 1 1 +
    exampleRates.deadGrowth 2 1 1 1 1 1 = 0 :=
  Rates.growth_sum_eq_zero _ (by norm_num [exampleRates])

/-! ## Velocities and time change -/

/-- For a constant volume source `H`, the radial velocity is `u(ρ) = η² H ρ / 3`. -/
example (η H ρ : ℝ) (hρ : ρ ≠ 0) : radialVelocity η (fun _ => H) ρ = η ^ 2 * H * ρ / 3 := by
  simp only [radialVelocity, intervalIntegral.integral_mul_const, integral_pow]
  field_simp
  ring

/-- A radial velocity linear in `ρ` (uniform expansion) has zero transport velocity. -/
example (k ρ : ℝ) : transportVelocity (fun s => k * s) ρ = 0 := by
  simp [transportVelocity]
  ring

/-- For a constant radius `R`, the rescaled time is `t / R²`. -/
example (R t : ℝ) : rescaledTime (fun _ => R) t = t / R ^ 2 := by
  simp [rescaledTime, div_eq_mul_inv]

/-! ## Noise -/

example (ρ : ℝ) : itoCorrection (fun (_ : Fin 2) (_ : ℝ) => (3 : ℝ)) ρ = 9 := by
  simp [itoCorrection]
  norm_num

/-- Fully correlated noise doubles the cross terms: with `C = [[1, 1], [1, 1]]` and
`k₀ = k₁ = 1` the correction is `2`, not the independent value `1`. -/
example (ρ : ℝ) :
    correlatedItoCorrection (fun _ _ => 1) (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) ρ = 2 ∧
      itoCorrection (fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)) ρ = 1 := by
  constructor <;> simp [correlatedItoCorrection, itoCorrection]

example (B : ℝ → Fin 1 → ℝ) (τ : ℝ) :
    noiseExponent (fun _ ρ => (1 - ρ ^ 2) ^ 2) B 1 τ = 0 :=
  noiseExponent_boundary (by norm_num) B τ

/-! ## Cost and the iteration estimate -/

/-- The cost of matching all targets with zero densities is `0`. -/
example (W : CostData) (T : ℝ) :
    cost W T (fun _ _ => 0) (fun _ _ => 0) W.r₁ W.r₂ W.r₃ W.r₄ = 0 := by
  simp [cost]

/-- A control off target by `1` on the boundary nutrient supply over `[0, 2]` costs `2`. -/
example (W : CostData) :
    cost W 2 (fun _ _ => 0) (fun _ _ => 0) W.r₁ W.r₂ (fun τ => W.r₃ τ + 1) W.r₄ = 2 := by
  simp [cost]

example : (1 : ℝ) * 1 ^ 2 / 2 < 1 := by norm_num

/-! ## The hypotheses of the deferred theorem hold for the source's example -/

/-- Constant functions lie in every parabolic Hölder space `C^{2+α, 1+α/2}`. -/
theorem holderParabolicTwo_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (S : Set (E × ℝ)) (k : ℝ) : HolderParabolicTwo α S (fun _ : E × ℝ => k) :=
  ⟨fun _ => contDiff_const, fun _ => differentiable_const _, ⟨0, by simp⟩, ⟨0, by simp⟩,
    ⟨0, fun _ _ _ _ => by
      beta_reduce
      rw [show (fderiv ℝ fun _ : E => k) = fun _ => 0 from funext fun _ => fderiv_const_apply k]
      simp only [fderiv_const_apply, sub_self, zero_mul]
      exact ContinuousLinearMap.opNorm_zero.le⟩, ⟨0, by simp⟩⟩

/-- Constant functions lie in every space `C^{1+β}[0, T]`. -/
theorem holderOne_const (β T k : ℝ) : HolderOne β T (fun _ => k) :=
  ⟨differentiable_const _, 0, fun s _ t _ => by simp⟩

/-- Linear functions lie in every space `C^{1+β}[0, T]`. -/
theorem holderOne_linear (β T k : ℝ) : HolderOne β T (fun τ => k * τ) :=
  ⟨by fun_prop, 0, fun s _ t _ => by simp⟩

/-- The noise profile `h(ρ) = (1 - ρ²)² / 10` is smooth with `h'(0) = 0` and `h(1) = 0`. -/
theorem noiseProfile_spec :
    ContDiff ℝ 2 (fun ρ : ℝ => (1 - ρ ^ 2) ^ 2 / 10) ∧
      deriv (fun ρ : ℝ => (1 - ρ ^ 2) ^ 2 / 10) 0 = 0 ∧ (1 - (1 : ℝ) ^ 2) ^ 2 / 10 = 0 := by
  refine ⟨by fun_prop, ?_, by norm_num⟩
  simp

/-- The source's example model with nonzero noise on every equation, driven by one Brownian
motion. -/
def exampleModel : TumourModel 0 :=
  { exampleRates with
    D₁ := 1 / 10
    D₂ := 1 / 10
    D₁_pos := by norm_num
    D₂_pos := by norm_num
    noiseC := fun _ ρ => (1 - ρ ^ 2) ^ 2 / 10
    noiseW := fun _ ρ => (1 - ρ ^ 2) ^ 2 / 10
    noiseP := fun _ ρ => (1 - ρ ^ 2) ^ 2 / 10
    noiseQ := fun _ ρ => (1 - ρ ^ 2) ^ 2 / 10
    noiseA := fun _ ρ => (1 - ρ ^ 2) ^ 2 / 10
    noiseR := fun _ => 1 / 10 }

/-- Initial and boundary data of the source's example (`c₀ = 12`, `w₀ = 14`), with constant
densities adding up to `N = 3`. -/
def exampleData : InitialData where
  c₀ := fun _ => 12
  w₀ := fun _ => 14
  p₀ := fun _ => 1
  q₀ := fun _ => 1
  a₀ := fun _ => 1
  c₁ := fun _ => 12
  w₁ := fun _ => 14
  η₀ := 1 / 10

/-- Cost data of the source's example. -/
def exampleCost : CostData where
  penaltyP := 1
  penaltyQ := 1
  r₁ := fun _ _ => -4
  r₂ := fun _ _ => 5
  r₃ := fun _ => -4
  r₄ := fun _ => 5

/-- Control bounds of the source's example, with the boundary bounds made to vanish at `τ = 0`. -/
def exampleBounds : ControlBounds where
  l₁ := fun _ _ => -5
  L₁ := fun _ _ => 0
  l₂ := fun _ _ => 0
  L₂ := fun _ _ => 10
  l₃ := fun τ => -5 * τ
  L₃ := fun _ => 0
  l₄ := fun _ => 0
  L₄ := fun τ => 10 * τ

/-- Non-vacuity of the hypotheses: Assumption 3.1, the initial conditions (30) and the control
data hypotheses hold for the example, with `α = 1/2` and `p = 6`. -/
theorem exampleHypotheses :
    Hypotheses exampleModel exampleData exampleCost exampleBounds (1 / 2) 6 where
  α_pos := by norm_num
  α_lt_one := by norm_num
  five_lt_p := by norm_num
  η₀_pos := by norm_num [exampleData]
  rates_smooth := by
    dsimp only [exampleModel, exampleRates]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop
  cells_smooth := ⟨contDiff_const, contDiff_const, contDiff_const⟩
  nutrient_trace := ⟨fun _ => 12, fun _ _ => holderParabolicTwo_const _ _ _, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  drug_trace := ⟨fun _ => 14, fun _ _ => holderParabolicTwo_const _ _ _, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  boundary_nonneg := fun _ _ => ⟨by norm_num [exampleData], by norm_num [exampleData]⟩
  noise_smooth := fun _ => ⟨noiseProfile_spec, noiseProfile_spec, noiseProfile_spec,
    noiseProfile_spec, noiseProfile_spec⟩
  nutrient_initial := fun _ _ => ⟨by norm_num [exampleData], le_rfl⟩
  drug_initial := fun _ _ => ⟨by norm_num [exampleData], le_rfl⟩
  initial_flux := ⟨by simp [exampleData], by simp [exampleData]⟩
  initial_compat := ⟨rfl, rfl⟩
  cells_initial := fun _ _ => by norm_num [exampleData, exampleModel, exampleRates]
  interior_data := fun _ _ => ⟨holderParabolicTwo_const _ _ _, holderParabolicTwo_const _ _ _,
    holderParabolicTwo_const _ _ _, holderParabolicTwo_const _ _ _,
    holderParabolicTwo_const _ _ _, holderParabolicTwo_const _ _ _⟩
  boundary_data := fun _ _ => ⟨holderOne_const _ _ _, holderOne_const _ _ _,
    holderOne_linear _ _ _, holderOne_const _ _ _, holderOne_const _ _ _, holderOne_linear _ _ _⟩
  bounds_start := by norm_num [exampleBounds]
  bounds_ordered := ⟨fun _ _ _ _ => by norm_num [exampleBounds], fun τ hτ => by
    simp only [exampleBounds]
    constructor <;> linarith⟩

/-- Non-vacuity of the admissible set: constant interior sources inside the bounds and zero
boundary supplies are admissible for the example on every horizon. -/
example (T : ℝ) :
    (⟨fun _ _ => -4, fun _ _ => 5, fun _ => 0, fun _ => 0⟩ : Control).Admissible T 6
      exampleBounds := by
  refine ⟨⟨continuousOn_const, fun _ _ _ _ => by norm_num [exampleBounds]⟩,
    ⟨continuousOn_const, fun _ _ _ _ => by norm_num [exampleBounds]⟩, ?_, ?_⟩
  · refine mem_boundaryAdmissible_of_contDiff contDiff_const rfl fun τ hτ => ?_
    simp only [exampleBounds]
    constructor <;> linarith [hτ.1]
  · refine mem_boundaryAdmissible_of_contDiff contDiff_const rfl fun τ hτ => ?_
    simp only [exampleBounds]
    constructor <;> linarith [hτ.1]

/-! ## The state, adjoint and projection conditions are jointly satisfiable -/

/-- A degenerate model: no reactions, no noise, unit diffusion and total density. -/
def zeroModel : TumourModel 0 where
  K₁ := fun _ => 0
  K₂ := fun _ => 0
  K₃ := fun _ => 0
  K₄ := fun _ => 0
  KA := fun _ => 0
  KB := fun _ => 0
  KD := fun _ => 0
  KP := fun _ => 0
  KQ := fun _ => 0
  G₁ := fun _ => 0
  G₂ := fun _ => 0
  KR := 0
  N := 1
  N_pos := one_pos
  D₁ := 1
  D₂ := 1
  D₁_pos := one_pos
  D₂_pos := one_pos
  noiseC := fun _ _ => 0
  noiseW := fun _ _ => 0
  noiseP := fun _ _ => 0
  noiseQ := fun _ _ => 0
  noiseA := fun _ _ => 0
  noiseR := fun _ => 0

/-- Constant data for the degenerate model. -/
def zeroData : InitialData where
  c₀ := fun _ => 1
  w₀ := fun _ => 1
  p₀ := fun _ => 1 / 3
  q₀ := fun _ => 1 / 3
  a₀ := fun _ => 1 / 3
  c₁ := fun _ => 1
  w₁ := fun _ => 1
  η₀ := 1

/-- The zero control. -/
def zeroControl : Control := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

/-- The constant state. -/
def constState : State :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1 / 3, fun _ _ => 1 / 3, fun _ _ => 1 / 3, fun _ => 1⟩

/-- The zero adjoint state. -/
def zeroAdjoint : Adjoint := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
  fun _ _ => 0, fun _ => 0⟩

/-- Cost data with no density penalty and zero targets. -/
def zeroCost : CostData := ⟨0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

/-- Bounds `[-1, 1]` for the interior sources and `[0, 0]` for the boundary supplies. -/
def zeroBounds : ControlBounds := ⟨fun _ _ => -1, fun _ _ => 1, fun _ _ => -1, fun _ _ => 1,
  fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem radialDeriv_const (k ρ τ : ℝ) : radialDeriv (fun _ _ => k) ρ τ = 0 := by
  simp [radialDeriv]

/-- Constant fields lie in the radial `W^{2,1}_p` space. -/
theorem radialSobolev_const (p T k : ℝ) : RadialSobolev p T (fun _ _ => k) := by
  have hd : radialDeriv (fun _ _ => k) = fun _ _ => 0 :=
    funext fun ρ => funext fun τ => radialDeriv_const k ρ τ
  have hdd : radialDeriv (radialDeriv (fun _ _ => k)) = fun _ _ => 0 := by
    rw [hd]
    exact funext fun ρ => funext fun τ => radialDeriv_const 0 ρ τ
  refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact continuousOn_const
  · rw [hd]
    exact Filter.Eventually.of_forall fun _ =>
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  · exact Filter.Eventually.of_forall fun _ =>
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  · rw [hdd]; exact MemLp.zero'
  · rw [hd]; simp only [mul_zero]; exact MemLp.zero'
  · simp only [deriv_const]; exact MemLp.zero'

theorem zero_noiseExponent (k : Fin 1 → ℝ → ℝ) (hk : k = fun _ _ => 0) (B : ℝ → Fin 1 → ℝ)
    (ρ τ : ℝ) : noiseExponent k B ρ τ = 0 := by
  simp [noiseExponent, hk]

theorem zeroModel_growth (η c w p q a : ℝ) : zeroModel.proliferatingGrowth η c w p q a = 0 ∧
    zeroModel.quiescentGrowth η c w p q a = 0 ∧ zeroModel.deadGrowth η c w p q a = 0 := by
  simp [Rates.proliferatingGrowth, Rates.quiescentGrowth, Rates.deadGrowth, Rates.volumeSource,
    zeroModel]

theorem zeroModel_uptake (c p q : ℝ) :
    zeroModel.nutrientUptake c p q = 0 ∧ zeroModel.drugUptake c p q = 0 := by
  simp [Rates.nutrientUptake, Rates.drugUptake, zeroModel]

theorem zero_itoCorrection (k : Fin 1 → ℝ → ℝ) (hk : k = fun _ _ => 0) (ρ : ℝ) :
    itoCorrection k ρ = 0 := by
  simp [itoCorrection, hk]

/-- The constant state solves the degenerate state system pathwise, for every path, exponent and
horizon. -/
theorem constState_isPathwiseState (B : ℝ → Fin 1 → ℝ) (p T : ℝ) :
    zeroModel.IsPathwiseState zeroData B p T zeroControl constState := by
  have hX : ∀ k : Fin 1 → ℝ → ℝ, k = (fun _ _ => 0) → ∀ ρ τ, noiseExponent k B ρ τ = 0 :=
    fun k hk => zero_noiseExponent k hk B
  have hv : ∀ ρ τ, zeroModel.velocity constState ρ τ = 0 := by
    intro ρ τ
    simp [TumourModel.velocity, TumourModel.source, Rates.volumeSource, radialVelocity, zeroModel,
      constState]
  have hdc : radialDeriv constState.c = fun _ _ => 0 :=
    funext fun ρ => funext fun τ => radialDeriv_const 1 ρ τ
  have hdw : radialDeriv constState.w = fun _ _ => 0 :=
    funext fun ρ => funext fun τ => radialDeriv_const 1 ρ τ
  have hdp : radialDeriv constState.p = fun _ _ => 0 :=
    funext fun ρ => funext fun τ => radialDeriv_const (1 / 3) ρ τ
  refine ⟨⟨?_, fun _ _ => rfl, fun τ _ => ⟨by simp [constState, zeroData, zeroControl],
      radialDeriv_const _ _ _⟩, ?_⟩, ⟨?_, fun _ _ => rfl, fun τ _ => ⟨by
        simp [constState, zeroData, zeroControl], radialDeriv_const _ _ _⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have : (fun ρ τ => Real.exp (-noiseExponent zeroModel.noiseC B ρ τ) * constState.c ρ τ) =
        fun _ _ => 1 := by
      funext ρ τ
      simp [hX zeroModel.noiseC rfl, constState]
    rw [this]
    exact radialSobolev_const p T 1
  · refine Filter.Eventually.of_forall fun z => ?_
    simp only [hX zeroModel.noiseC rfl, radialLaplacian, hdc, radialDeriv_const, hv,
      (zeroModel_uptake _ _ _).1, zero_itoCorrection zeroModel.noiseC rfl, zeroControl, neg_zero,
        Real.exp_zero, one_mul, mul_zero, zero_mul, add_zero, sub_zero]
    exact hasDerivAt_const _ _
  · have : (fun ρ τ => Real.exp (-noiseExponent zeroModel.noiseW B ρ τ) * constState.w ρ τ) =
        fun _ _ => 1 := by
      funext ρ τ
      simp [hX zeroModel.noiseW rfl, constState]
    rw [this]
    exact radialSobolev_const p T 1
  · refine Filter.Eventually.of_forall fun z => ?_
    simp only [hX zeroModel.noiseW rfl, radialLaplacian, hdw, radialDeriv_const, hv,
      (zeroModel_uptake _ _ _).2, zero_itoCorrection zeroModel.noiseW rfl, zeroControl, neg_zero,
        Real.exp_zero, one_mul, mul_zero, zero_mul, add_zero, sub_zero]
    exact hasDerivAt_const _ _
  · refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_,
      fun ρ _ τ _ => ?_⟩
    · rw [hdp]; exact continuousOn_const
    · simp only [hX zeroModel.noiseP rfl, hdp, hv, TumourModel.cellVelocity, transportVelocity,
        (zeroModel_growth _ _ _ _ _ _).1, zero_itoCorrection zeroModel.noiseP rfl, neg_zero,
          Real.exp_zero, one_mul, mul_zero, zero_mul, add_zero, sub_zero,
            intervalIntegral.integral_zero]
      rfl
  · refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_,
      fun ρ _ τ _ => ?_⟩
    · rw [show radialDeriv constState.q = fun _ _ => 0 from hdp]; exact continuousOn_const
    · simp only [hX zeroModel.noiseQ rfl, show radialDeriv constState.q = fun _ _ => 0 from hdp, hv,
        TumourModel.cellVelocity, transportVelocity, (zeroModel_growth _ _ _ _ _ _).2.1,
        zero_itoCorrection zeroModel.noiseQ rfl, neg_zero, Real.exp_zero, one_mul, mul_zero,
          zero_mul, add_zero, sub_zero, intervalIntegral.integral_zero]
      rfl
  · refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_,
      fun ρ _ τ _ => ?_⟩
    · rw [show radialDeriv constState.a = fun _ _ => 0 from hdp]; exact continuousOn_const
    · simp only [hX zeroModel.noiseA rfl, show radialDeriv constState.a = fun _ _ => 0 from hdp, hv,
        TumourModel.cellVelocity, transportVelocity, (zeroModel_growth _ _ _ _ _ _).2.2,
        zero_itoCorrection zeroModel.noiseA rfl, neg_zero, Real.exp_zero, one_mul, mul_zero,
          zero_mul, add_zero, sub_zero, intervalIntegral.integral_zero]
      rfl
  · have hr : ∀ i, zeroModel.noiseR i = 0 := fun _ => rfl
    exact ⟨continuousOn_const, fun τ _ => by
      simp only [TumourModel.radiusNoise, TumourModel.radiusCorrection, hr, hv, zero_mul,
        Finset.sum_const_zero, neg_zero, Real.exp_zero, one_mul, mul_zero, sub_zero,
        intervalIntegral.integral_zero, add_zero, pow_two, zero_div]
      rfl⟩

theorem zeroAdjoint_coupling (j : Fin 6) (ρ τ : ℝ) :
    zeroModel.coupling constState zeroAdjoint j ρ τ = 0 := by
  simp [TumourModel.coupling, TumourModel.couplingF, TumourModel.couplingA,
    TumourModel.densityPairing, zeroAdjoint]

theorem zeroAdjoint_radiusForcing (τ : ℝ) :
    zeroModel.radiusForcing constState zeroAdjoint τ = 0 := by
  simp [TumourModel.radiusForcing, TumourModel.couplingF, TumourModel.couplingA,
    TumourModel.densityPairing, zeroAdjoint]

/-- The zero adjoint solves the degenerate adjoint system pathwise along the constant state,
for every path, exponent and horizon. -/
theorem zeroAdjoint_isPathwiseAdjoint (B : ℝ → Fin 1 → ℝ) (p T : ℝ) :
    zeroModel.IsPathwiseAdjoint zeroCost B p T constState zeroAdjoint := by
  have hz : radialDeriv (fun _ _ => (0 : ℝ)) = fun _ _ => 0 :=
    funext fun ρ => funext fun τ => radialDeriv_const 0 ρ τ
  have hpar : ∀ (D : ℝ) (X : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (F : ℝ → ℝ → ℝ),
      (∀ ρ τ, F ρ τ = 0) → IsPathwiseParabolic p T D X κ (fun _ _ => 0) F T 0 0 := by
    intro D X κ F hF
    refine ⟨?_, fun _ _ => rfl, fun _ _ => ⟨rfl, radialDeriv_const 0 _ _⟩,
      Filter.Eventually.of_forall fun z => ?_⟩
    · simp only [mul_zero]
      exact radialSobolev_const p T 0
    · simp only [mul_zero, radialLaplacian, hz, hF, add_zero, sub_zero]
      exact hasDerivAt_const _ _
  have htr : ∀ (X : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (F : ℝ → ℝ → ℝ),
      (∀ ρ τ, F ρ τ = 0) → IsPathwiseTransport T X κ (fun _ _ => 0) F T 0 := by
    intro X κ F hF
    refine ⟨continuousOn_const, fun _ _ _ _ => differentiableWithinAt_const _, ?_,
      fun ρ _ τ _ => ?_⟩
    · rw [hz]; exact continuousOn_const
    · simp [hF]
  refine ⟨hpar _ _ _ _ fun ρ τ => ?_, hpar _ _ _ _ fun ρ τ => ?_, htr _ _ _ fun ρ τ => ?_,
    htr _ _ _ fun ρ τ => ?_, htr _ _ _ fun ρ τ => ?_, ⟨continuousOn_const, fun τ _ => ?_⟩⟩
  all_goals
    simp only [zeroAdjoint_coupling, zeroAdjoint_radiusForcing]
    simp [zeroAdjoint, zeroCost, hz]

/-- The zero control satisfies the projection formulas with the zero adjoint. -/
theorem zeroControl_satisfiesProjection (T : ℝ) :
    zeroModel.SatisfiesProjection zeroCost zeroBounds T zeroControl zeroAdjoint := by
  refine ⟨fun ρ _ τ _ => ⟨?_, ?_⟩, fun τ _ => ⟨?_, ?_⟩⟩ <;>
    norm_num [clip, zeroControl, zeroAdjoint, zeroCost, zeroBounds, radialDeriv_const]

/-- Non-vacuity of the conclusion's shape: a state, an adjoint and a control satisfying the state
system, the adjoint system and the projection formulas together exist (for the degenerate
model), along every path and on every horizon. -/
example (B : ℝ → Fin 1 → ℝ) (p T : ℝ) : ∃ (u : Control) (S : State) (Z : Adjoint),
    zeroModel.IsPathwiseState zeroData B p T u S ∧ zeroModel.IsPathwiseAdjoint zeroCost B p T S Z ∧
      zeroModel.SatisfiesProjection zeroCost zeroBounds T u Z :=
  ⟨zeroControl, constState, zeroAdjoint, constState_isPathwiseState B p T,
    zeroAdjoint_isPathwiseAdjoint B p T, zeroControl_satisfiesProjection T⟩

/-! ## Further checks of the proved theorems -/

/-- The optimality map `u ↦ u / 2` (a `1/2`-Lipschitz adjoint map followed by the identity) has
the unique fixed point `0`. -/
example : ∃! u : ℝ, id ((1 / 2 : ℝ) * u) = u := by
  refine existsUnique_fixedPoint_of_lipschitz (L := 1 / 2) ?_ LipschitzWith.id (by norm_num)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, ← mul_sub, abs_mul]
  norm_num

/-- A constant radius gives zero boundary velocity: `R' = 0 = u(1, τ) / R` for `u(1, τ) = 0`. -/
example : HasDerivAt (fun _ : ℝ => (2 : ℝ)) (0 / 2) 1 := by
  refine hasDerivAt_radius (η := fun _ => 2) (τ := fun t => t / 4) (fun _ => rfl) ?_ ?_
    (by norm_num)
  · convert (hasDerivAt_id (1 : ℝ)).div_const 4 using 1 <;> norm_num
  · simpa using hasDerivAt_const ((1 : ℝ) / 4) (2 : ℝ)

/-- The admissible-value gap: at `a = 0` on `[0, 1]` with `x = 1`, the variational expression
`(a - x)(𝓕(x) - a) = -1` is at most `-(a - 𝓕(x))² = -1`. -/
example : ((0 : ℝ) - 1) * (clip 0 1 1 - 0) ≤ -((0 : ℝ) - clip 0 1 1) ^ 2 :=
  variational_gap zero_le_one ⟨le_rfl, zero_le_one⟩

/-- Pathwise optimality gives the expected-cost inequality (here on a Dirac measure). -/
example : ∫ _ω, (fun (_ : Unit) (v : ℝ) => v ^ 2) () 0 ∂(Measure.dirac ()) ≤
    ∫ _ω, (fun (_ : Unit) (v : ℝ) => v ^ 2) () 3 ∂(Measure.dirac ()) :=
  integral_le_of_ae_pathwise_optimal (A := fun _ => univ) (ustar := fun _ => (0 : ℝ))
    (u := fun _ => (3 : ℝ)) (J := fun _ v => v ^ 2)
    (Filter.Eventually.of_forall fun _ v _ => by nlinarith [sq_nonneg v])
    (Filter.Eventually.of_forall fun _ => mem_univ _) (integrable_const _) (integrable_const _)

end

end DomainsTest.Biology.CancerGenomics.StochasticFreeBoundaryTumour
