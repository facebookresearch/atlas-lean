/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for mutation in neutral multitype branching diffusions

* The mutation rate matrix: the total mutation rate of a lineage, its sign for `θ ≥ 0` and
  stochastic `P` from `isRateMatrix_mutationRateMatrix`, an example, and a stationary distribution
  of `P` as a null left vector of it.
* The hypotheses of the wanted theorem `quasiStationaryLaplace_firstOrder` (in `WantedExt`) hold
  together for `d = 1`, `P = 1`, `π = 1` and `x₀ = 1`, with the laws of Feller's branching
  diffusion with diffusion coefficient `1/2` and growth rate `-1/2`
  (`MathlibExt.Probability.MultitypeFellerDiffusion.solvesBackwardEquation_transitionKernel`), whose
  Laplace transform given a positive total mass tends to `1 / (1 + φ)`
  (`tendsto_survivalLaplace_fellerLaws`), that of the exponential law of mean `1`, the single-type
  quasi-stationary law of Burden and Griffiths (2023, Eq. (11) as numbered in arXiv:2107.13197v3,
  with `|α| = 1/2`); and so does its conclusion (`quasiStationary_conclusion_one`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set Asymptotics
open scoped NNReal ENNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.MultitypeBranching

open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
open MathlibExt.Probability.MultitypeFellerDiffusion

/-! ### The mutation rate matrix -/

/-- The total mutation rate of a lineage of type `i` is `-γᵢᵢ = ½ θ (1 - Pᵢᵢ)`, for every `θ`, `P`
and `i`. -/
theorem neg_mutationRateMatrix_self {d : ℕ} (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    -mutationRateMatrix θ P i i = θ / 2 * (1 - P i i) := by
  simp [mutationRateMatrix]
  ring

/-- For `θ ≥ 0` and a stochastic `P`, the total mutation rate `½ θ (1 - Pᵢᵢ)` of a lineage is
nonnegative, from the diagonal of the rate matrix (`ProbabilityTheory.IsRateMatrix.diag_nonpos`). -/
example {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) (i : Fin d) :
    0 ≤ θ / 2 * (1 - P i i) := by
  rw [← neg_mutationRateMatrix_self]
  exact neg_nonneg.2 ((isRateMatrix_mutationRateMatrix hθ hP).diag_nonpos i)

/-- For `θ = 2`, the matrix `P` that swaps two types gives the rate matrix `!![-1, 1; 1, -1]`. -/
example : mutationRateMatrix 2 !![0, 1; 1, 0] = !![-1, 1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutationRateMatrix]

/-- A stationary vector of `P` is a null left vector of `½ θ (P - 1)`: `π γ = 0`. -/
theorem vecMul_mutationRateMatrix {d : ℕ} (θ : ℝ) {P : Matrix (Fin d) (Fin d) ℝ}
    {π : Fin d → ℝ} (hπ : π ᵥ* P = π) :
    π ᵥ* mutationRateMatrix θ P = 0 := by
  rw [mutationRateMatrix, vecMul_smul, vecMul_sub, hπ, vecMul_one, sub_self, smul_zero]

/-- The mutation rate matrix of `P = 1` is `0`. -/
theorem mutationRateMatrix_one {d : ℕ} (θ : ℝ) :
    mutationRateMatrix θ (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [mutationRateMatrix]

/-! ### One type: the hypotheses and the conclusion of the theorem hold together -/

section Feller

open MathlibExt.Probability.FellerBranchingDiffusion

/-- The laws, read on `ℝ^1`, of Feller's branching diffusion with diffusion coefficient `1/2` and
growth rate `-1/2`, started at `1` (`FellerBranchingDiffusion.transitionKernel`). -/
noncomputable def fellerLaws (t : ℝ) : Measure (Fin 1 → ℝ) :=
  (transitionKernel (1 / 2) (-1 / 2) t 1).map fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)

private theorem measurable_coe_fin_one :
    Measurable fun y : ℝ≥0 => (fun _ : Fin 1 => (y : ℝ)) :=
  Measurable.of_eval fun _ => measurable_coe_nnreal_real

-- For `t ≥ 0` and `φ₀ ≥ 0`, the Laplace transform at `φ` of `fellerLaws t` given a positive total
-- mass is `(e^{-v_t(φ₀)} - p_t) / (1 - p_t)`, with `p_t = κ_t(1)({0})` the extinction probability.
private theorem survivalLaplace_fellerLaws {t : ℝ} (ht : 0 ≤ t) (φ : Fin 1 → ℝ) (hφ : 0 ≤ φ 0) :
    survivalLaplace (fellerLaws t) φ =
      (Real.exp (-((1 : ℝ≥0) * laplaceExponent (1 / 2) (-1 / 2) t (φ 0))) -
          (transitionKernel (1 / 2) (-1 / 2) t 1).real {0}) /
        (1 - (transitionKernel (1 / 2) (-1 / 2) t 1).real {0}) := by
  have hprob := isProbabilityMeasure_transitionKernel (b := 1 / 2) (by norm_num) (-1 / 2) t 1
  set κ := transitionKernel (1 / 2) (-1 / 2) t 1
  have hS : MeasurableSet {z : Fin 1 → ℝ | 0 < ∑ i, z i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : (fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)) ⁻¹' {z : Fin 1 → ℝ | 0 < ∑ i, z i} =
      {0}ᶜ := by
    ext y
    simp [pos_iff_ne_zero]
  have hc : Continuous (laplaceTest φ) := by
    unfold laplaceTest
    simp only [dotProduct]
    fun_prop
  have hint : Integrable (fun y : ℝ≥0 => Real.exp (-(φ 0 * y))) κ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun y : ℝ≥0 =>
      Real.exp (-(φ 0 * y))).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hφ (NNReal.coe_nonneg y))))
  rw [survivalLaplace, fellerLaws, ProbabilityTheory.cond,
    Measure.map_apply measurable_coe_fin_one hS, Measure.restrict_map measurable_coe_fin_one hS,
    integral_smul_measure,
    integral_map measurable_coe_fin_one.aemeasurable hc.aestronglyMeasurable, hpre]
  simp only [laplaceTest, dotProduct, Fin.sum_univ_one]
  rw [setIntegral_compl (measurableSet_singleton 0) hint, integral_singleton,
    integral_exp_neg_mul_transitionKernel (by norm_num) ht 1 hφ, ENNReal.toReal_inv,
    ← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton 0)]
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul, mul_one]
  ring

-- `(1 - e^{-c}) / c → 1` along `c → 0⁺`.
private theorem tendsto_one_sub_exp_neg_div {l : Filter ℝ} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
    (hc0 : ∀ᶠ t in l, 0 < c t) :
    Tendsto (fun t => (1 - Real.exp (-c t)) / c t) l (𝓝 1) := by
  have hneg : Tendsto (fun t => -c t) l (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.neg, hc0.mono fun t h => neg_lt_zero.2 h⟩
  have h := ((Real.hasDerivAt_exp 0).tendsto_slope_zero_left).comp hneg
  rw [Real.exp_zero] at h
  refine h.congr' (hc0.mono fun t ht => ?_)
  simp only [Function.comp, zero_add, smul_eq_mul]
  field_simp
  ring

-- If `a, b → 0⁺` and `a / b → L`, then `(e^{-a} - e^{-b}) / (1 - e^{-b}) → 1 - L`.
private theorem tendsto_exp_neg_sub_div {l : Filter ℝ} {a b : ℝ → ℝ} {L : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (ha0 : ∀ᶠ t in l, 0 < a t)
    (hb0 : ∀ᶠ t in l, 0 < b t) (hab : Tendsto (fun t => a t / b t) l (𝓝 L)) :
    Tendsto (fun t => (Real.exp (-a t) - Real.exp (-b t)) / (1 - Real.exp (-b t))) l
      (𝓝 (1 - L)) := by
  have hlim := ((tendsto_one_sub_exp_neg_div ha ha0).mul hab).div
    (tendsto_one_sub_exp_neg_div hb hb0) one_ne_zero
  rw [Pi.div_def] at hlim
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  simp only [one_mul, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [ha0, hb0] with t hat hbt
  have h1 : Real.exp (-b t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1' : 1 - Real.exp (-b t) ≠ 0 := by linarith
  field_simp
  ring

/-- **The Yaglom limit for one type.** For every `φ` with `φ₀ > 0`, the Laplace transform at `φ`
of `fellerLaws t` (diffusion coefficient `1/2`, growth rate `-1/2`, started at `1`) conditioned on a
positive total mass tends to `1 / (1 + φ₀)` as `t → ∞`, the Laplace transform of the exponential law
of mean `1`. -/
theorem tendsto_survivalLaplace_fellerLaws (φ : Fin 1 → ℝ) (hφ : 0 < φ 0) :
    Tendsto (fun t => survivalLaplace (fellerLaws t) φ) atTop (𝓝 (1 / (1 + φ 0))) := by
  set u := φ 0 with hu_def
  -- `E t = e^{-t/2}` and the growth `g_t = 2 (1 - E t)`.
  have hE : Tendsto (fun t : ℝ => Real.exp (-1 / 2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hg : ∀ t, growth (-1 / 2) t = 2 * (1 - Real.exp (-1 / 2 * t)) := by
    intro t
    simp only [growth, show (-1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    ring
  have hEpos : ∀ t, 0 < Real.exp (-1 / 2 * t) := fun t => Real.exp_pos _
  have hElt : ∀ t, 0 < t → Real.exp (-1 / 2 * t) < 1 := fun t ht =>
    Real.exp_lt_one_iff.2 (by linarith)
  -- `a t = v_t(u)` and `b t = m_t`.
  have ha_eq : ∀ t, laplaceExponent (1 / 2) (-1 / 2) t u =
      u * Real.exp (-1 / 2 * t) / (1 + u * (1 - Real.exp (-1 / 2 * t))) := by
    intro t
    rw [laplaceExponent, hg]
    ring_nf
  have hb_eq : ∀ t, clusterMean (1 / 2) (-1 / 2) t =
      Real.exp (-1 / 2 * t) / (1 - Real.exp (-1 / 2 * t)) := by
    intro t
    rw [clusterMean, hg]
    ring_nf
  have hEt : Tendsto (fun t : ℝ => 1 - Real.exp (-1 / 2 * t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
  have ha : Tendsto (fun t => laplaceExponent (1 / 2) (-1 / 2) t u) atTop (𝓝 0) := by
    simp only [ha_eq]
    have := (hE.const_mul u).div ((hEt.const_mul u).const_add 1) (by positivity)
    rw [Pi.div_def] at this
    simpa using this
  have hb : Tendsto (fun t => clusterMean (1 / 2) (-1 / 2) t) atTop (𝓝 0) := by
    simp only [hb_eq]
    have := hE.div hEt one_ne_zero
    rw [Pi.div_def] at this
    simpa using this
  have ha0 : ∀ᶠ t in atTop, 0 < laplaceExponent (1 / 2) (-1 / 2) t u := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ha_eq]
    have := hElt t ht
    have := hEpos t
    have : 0 < 1 - Real.exp (-1 / 2 * t) := by linarith
    positivity
  have hb0 : ∀ᶠ t in atTop, 0 < clusterMean (1 / 2) (-1 / 2) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hb_eq]
    have := hElt t ht
    have := hEpos t
    have : 0 < 1 - Real.exp (-1 / 2 * t) := by linarith
    positivity
  have hab : Tendsto (fun t => laplaceExponent (1 / 2) (-1 / 2) t u /
      clusterMean (1 / 2) (-1 / 2) t) atTop (𝓝 (u / (1 + u))) := by
    have h := (hEt.const_mul u).div ((hEt.const_mul u).const_add 1) (by positivity)
    rw [Pi.div_def] at h
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ha_eq, hb_eq]
    have := hElt t ht
    have := hEpos t
    have : 0 < 1 - Real.exp (-1 / 2 * t) := by linarith
    have : 0 < 1 + u * (1 - Real.exp (-1 / 2 * t)) := by positivity
    field_simp
  have key := tendsto_exp_neg_sub_div ha hb ha0 hb0 hab
  have h1 : 1 - u / (1 + u) = 1 / (1 + u) := by
    field_simp
    ring
  rw [h1] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hb0] with t ht hbt
  rw [survivalLaplace_fellerLaws ht.le φ hφ.le, measureReal_def,
    transitionKernel_singleton_zero (by norm_num) ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [NNReal.coe_one, mul_one, one_mul, hu_def]

/-- **The hypotheses hold together for one type.** With `d = 1`, `P = 1`, `π = 1` and `x₀ = 1`,
every hypothesis of the wanted theorem `quasiStationaryLaplace_firstOrder` (in `WantedExt`) holds
for every `φ` with `φ₀ > 0`, with `μ θ = fellerLaws` for every `θ` and
`ζ(θ) = 1 / (1 + φ₀)`. -/
theorem quasiStationary_hypotheses_one (φ : Fin 1 → ℝ) (hφ : 0 < φ 0) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ rowStochastic ℝ (Fin 1) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible ∧
      (∀ i, 0 ≤ (1 : Fin 1 → ℝ) i) ∧ ∑ i, (1 : Fin 1 → ℝ) i = 1 ∧
      (1 : Fin 1 → ℝ) ᵥ* (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (∀ θ : ℝ, 0 < θ →
        SolvesBackwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ 1) 1 fellerLaws) ∧
      (∀ i, 0 < φ i) ∧
      ∀ θ : ℝ, 0 < θ →
        Tendsto (fun t => survivalLaplace (fellerLaws t) φ) atTop (𝓝 (1 / (1 + φ 0))) := by
  refine ⟨one_mem _, ?_, fun _ => zero_le_one, by simp, vecMul_one _, fun θ _ => ?_,
    fun i => by fin_cases i; exact hφ, fun _ _ => tendsto_survivalLaplace_fellerLaws φ hφ⟩
  · rw [isIrreducible_iff_exists_pow_pos (fun i j => by fin_cases i; fin_cases j; simp)]
    intro i j
    exact ⟨1, one_pos, by fin_cases i; fin_cases j; simp⟩
  · rw [mutationRateMatrix_one]
    have h := solvesBackwardEquation_transitionKernel (b := 1 / 2) (by norm_num) (-1 / 2) 1
    have h1 : (fun _ : Fin 1 => ((1 : ℝ≥0) : ℝ)) = 1 := by
      funext
      simp
    rwa [h1] at h

/-- For every `φ`, with `d = 1`, `P = 1` and `π = 1`, the limit `ζ(θ) = 1 / (1 + φ₀)` of
`tendsto_survivalLaplace_fellerLaws` meets the conclusion of the wanted theorem
`quasiStationaryLaplace_firstOrder` (in `WantedExt`) exactly: its first-order term vanishes. -/
theorem quasiStationary_conclusion_one (φ : Fin 1 → ℝ) :
    (fun θ : ℝ => 1 / (1 + φ 0) - (∑ i, (1 : Fin 1 → ℝ) i / (1 + φ i) -
        θ * ∑ i, ∑ j, (1 : Fin 1 → ℝ) j * (1 : Matrix (Fin 1) (Fin 1) ℝ) j i * (1 + φ i) *
          (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 * (Real.log (1 + φ i) / φ i))) =o[𝓝[>] 0]
      fun θ => θ := by
  have h : (fun θ : ℝ => 1 / (1 + φ 0) - (∑ i, (1 : Fin 1 → ℝ) i / (1 + φ i) -
      θ * ∑ i, ∑ j, (1 : Fin 1 → ℝ) j * (1 : Matrix (Fin 1) (Fin 1) ℝ) j i * (1 + φ i) *
        (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 * (Real.log (1 + φ i) / φ i))) = fun _ => 0 := by
    funext θ
    simp
  rw [h]
  exact Asymptotics.isLittleO_zero _ _

end Feller

end DomainsTest.Biology.PopulationGenetics.Diffusion.MultitypeBranching
