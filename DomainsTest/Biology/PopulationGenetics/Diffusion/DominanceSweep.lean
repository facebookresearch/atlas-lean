/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tests for the sweep model with dominance: the Wright–Fisher chain, the drift and scale
function, the Green functions in the neutral case, the conditioned drift, constant solutions and
non-solutions of the martingale problems, fixation and explosion times, the structured-coalescent
rates and single-lineage probability, the explosion objects, and Catalan's constant. -/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweep

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb diffusionGenerator)

/-! ### The Wright–Fisher chain -/

/-- With one diploid, one `B` copy, `s = 1` and `h = 0`, selection raises the frequency
`1 / 2` to `3 / 5`. -/
example : selectedFreq 1 1 0 1 = 3 / 5 := by norm_num [selectedFreq]

/-- Negative example: with selection the post-selection frequency is not the current one. -/
example : selectedFreq 1 1 0 1 ≠ 1 / 2 := by norm_num [selectedFreq]

/-- Without selection the frequency is unchanged. -/
example : selectedFreq 3 0 (1 / 3) 2 = 1 / 3 := by
  rw [selectedFreq_neutral (by norm_num)]
  norm_num

/-- Boundaries: a lost allele stays lost and a fixed one stays fixed. -/
example : selectedFreq 2 (1 / 2) 0 0 = 0 ∧ selectedFreq 2 (1 / 2) 0 (2 * 2) = 1 :=
  ⟨selectedFreq_zero 2 _ _, selectedFreq_two_mul (by norm_num) (by norm_num) 0⟩

/-- A neutral transition from one copy out of two to no copies has probability `1 / 4`. -/
example : wfTransition 1 0 0 1 0 = 1 / 4 := by
  rw [wfTransition, selectedFreq_neutral (by norm_num)]
  norm_num

/-- Negative example: more than `2N` copies is impossible. -/
example : wfTransition 1 0 0 1 3 = 0 := by simp [wfTransition]

/-- The transition probabilities from one copy sum to one. -/
example : ∑ j ∈ Finset.range (2 * 1 + 1), wfTransition 1 (1 / 2) (1 / 4) 1 j = 1 :=
  sum_wfTransition 1 _ _ 1

/-! ### Drift, scale density and scale function -/

/-- At frequency `1 / 2` the drift is `α / 8`, whatever the dominance. -/
example (α h : ℝ) : sweepDrift α h (1 / 2) = α / 8 := by
  simp only [sweepDrift]
  ring

/-- Negative example: at frequency `1 / 4` a recessive and a dominant allele have different
drifts. -/
example : sweepDrift 1 0 (1 / 4) ≠ sweepDrift 1 1 (1 / 4) := by norm_num [sweepDrift]

/-- The sweep drift is Kimura's dominance drift with `c = α / 2`. -/
example (α h x : ℝ) :
    sweepDrift α h x = MathlibExt.Biology.PopulationGenetics.Diffusion.dominanceDrift (α / 2) h x :=
  congrFun (sweepDrift_eq_dominanceDrift α h) x

/-- The scale density is `1` at `y = 0`. -/
example (α h : ℝ) : sweepScaleDensity α h 0 = 1 := by simp [sweepScaleDensity]

/-- Negative example: for `α = 1` and `h = 1 / 2` the density at `y = 1` is `e⁻¹ ≠ 1`. -/
example : sweepScaleDensity 1 (1 / 2) 1 ≠ 1 := by
  simp only [sweepScaleDensity]
  norm_num

/-- Without selection the scale function is the identity. -/
theorem sweepScale_neutral (h x : ℝ) : sweepScale 0 h x = x := by
  simp [sweepScale, sweepScaleDensity]

/-- Without selection the scale function is the identity. -/
example (h : ℝ) : sweepScale 0 h (1 / 3) = 1 / 3 := sweepScale_neutral h _

/-- Negative example: the oriented scale function is negative to the left of `0`. -/
example (α h : ℝ) : sweepScale α h (-1) < 0 := by
  have hpos : 0 < ∫ y in (-1 : ℝ)..0, sweepScaleDensity α h y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_sweepScaleDensity α h).intervalIntegrable _ _) (fun _ _ => exp_pos _)
      (by norm_num)
  rw [sweepScale, intervalIntegral.integral_symm]
  linarith

/-- Without selection the fixation probability is the starting frequency. -/
example (h : ℝ) : fixationProb (sweepDrift 0 h) (fun x => x * (1 - x)) (1 / 4) = 1 / 4 := by
  rw [fixationProb_sweepDrift 0 h ⟨by norm_num, by norm_num⟩, sweepScale_neutral,
    sweepScale_neutral]
  norm_num

/-- The recessive scale function rescales to the Gaussian one. -/
example : sweepScale 4 0 1 = explosionScale 2 / 2 := by
  have h := sweepScale_zero_eq (α := 4) (by norm_num) 1
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h
  simpa using h

/-! ### Green functions in the neutral case -/

/-- Without selection the conditioned sojourn density from `0` is `2`. -/
theorem sweepGreen_neutral_lower (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    sweepGreen 0 h 0 ξ = 2 := by
  have h0 : ξ ≠ 0 := hξ.1.ne'
  have h1 : 1 - ξ ≠ 0 := (sub_pos.2 hξ.2).ne'
  simp only [sweepGreen, hξ.1.le, ↓reduceIte, sweepScale_neutral]
  simp only [sweepScaleDensity]
  norm_num
  field_simp

/-- Without selection the conditioned sojourn density from `0` is `2` inside `(0, 1)`. -/
example (h : ℝ) : sweepGreen 0 h 0 (1 / 3) = 2 :=
  sweepGreen_neutral_lower h ⟨by norm_num, by norm_num⟩

/-- Negative example: for `ξ < x` the density depends on `x`, `G*(1 / 2, 1 / 4) = 2 / 3`. -/
example (h : ℝ) : sweepGreen 0 h (1 / 2) (1 / 4) = 2 / 3 := by
  simp only [sweepGreen, sweepScale_neutral, sweepScaleDensity]
  norm_num

/-- Negative example: from frequency `1` no time is spent at lower frequencies. -/
example (α h : ℝ) : sweepGreen α h 1 (1 / 2) = 0 := by
  simp only [sweepGreen]
  norm_num

/-- The Green function agrees with Kimura's conditioned sojourn density. -/
example (α h : ℝ) :
    sweepGreen α h (1 / 2) (1 / 3) =
      MathlibExt.Biology.PopulationGenetics.Diffusion.conditionalGreen (sweepDrift α h)
        (fun x => x * (1 - x)) (1 / 2) (1 / 3) :=
  sweepGreen_eq_conditionalGreen α h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Without selection the mean conditioned fixation time from `0` is `2`. -/
example (h : ℝ) : sweepMeanTime 0 h = 2 := by
  have hne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 1 := by
    rw [ae_iff]
    simp
  have hcongr : sweepMeanTime 0 h = ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with ξ hξ hξI
    rw [uIoc_of_le zero_le_one] at hξI
    exact sweepGreen_neutral_lower h ⟨hξI.1, lt_of_le_of_ne hξI.2 hξ⟩
  rw [hcongr]
  simp

/-- The Green-integral variance is nonnegative. -/
example (α h : ℝ) : 0 ≤ sweepTimeVariance α h :=
  (sweepMeanTime_nonneg_and_sweepTimeVariance_nonneg α h).2

/-! ### The conditioned drift -/

/-- The conditioned drift is `1` at `0` and `0` at `1`. -/
example (α h : ℝ) : conditionedSweepDrift α h 0 = 1 ∧ conditionedSweepDrift α h 1 = 0 :=
  ⟨by simp [conditionedSweepDrift], (tendsto_conditionedSweepDrift_zero α h).2⟩

/-- Without selection the conditioned drift is `1 - x` inside `(0, 1]`. -/
example (h : ℝ) : conditionedSweepDrift 0 h (1 / 2) = 1 / 2 := by
  simp only [conditionedSweepDrift, sweepScale_neutral, sweepDrift, sweepScaleDensity]
  norm_num

/-- Negative example: the conditioned drift exceeds the unconditioned one at `1 / 2`. -/
example (h : ℝ) : conditionedSweepDrift 0 h (1 / 2) ≠ sweepDrift 0 h (1 / 2) := by
  simp only [conditionedSweepDrift, sweepScale_neutral, sweepDrift, sweepScaleDensity]
  norm_num

/-! ### Solutions and non-solutions of the martingale problems -/

/-- A constant process at a zero of the drift and of the variance is a solution. -/
theorem martingale_const_process (b : ℝ → ℝ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hb : b c = 0) (hcc : c * (1 - c) = 0) :
    IsWrightFisherDriftSolution b (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
      (Measure.dirac ()) (fun _ _ => c) := by
  refine ⟨fun _ _ => hc, fun _ => continuous_const, fun _ => stronglyMeasurable_const,
    fun f _ => ?_⟩
  have hz : (fun (t : ℝ≥0) (_ : Unit) => f c - f c -
      ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b (fun x => x * (1 - x)) f c) = 0 := by
    funext t ω
    simp [diffusionGenerator, hb, hcc]
  rw [hz]
  exact martingale_zero (E := ℝ) _ _

/-- A process sitting at `0` or at `1` solves the sweep martingale problem. -/
example (α h : ℝ) :
    IsWrightFisherDriftSolution (sweepDrift α h) ⊤ (Measure.dirac ()) (fun _ _ => (0 : ℝ)) ∧
      IsWrightFisherDriftSolution (sweepDrift α h) ⊤ (Measure.dirac ()) (fun _ _ => (1 : ℝ)) :=
  ⟨martingale_const_process _ 0 ⟨le_rfl, zero_le_one⟩ (by simp [sweepDrift]) (by ring),
    martingale_const_process _ 1 ⟨zero_le_one, le_rfl⟩ (by simp [sweepDrift]) (by ring)⟩

/-- A process sitting at `1` solves the conditioned martingale problem. -/
example (α h : ℝ) :
    IsWrightFisherDriftSolution (conditionedSweepDrift α h) ⊤ (Measure.dirac ())
      (fun _ _ => (1 : ℝ)) :=
  martingale_const_process _ 1 ⟨zero_le_one, le_rfl⟩
    (tendsto_conditionedSweepDrift_zero α h).2 (by ring)

/-- A nonconstant linear deterministic process is not a martingale. -/
theorem not_martingale_linear (c : ℝ) (hc : c ≠ 0) :
    ¬ Martingale (fun (t : ℝ≥0) (_ : Unit) => -((t : ℝ) * c))
      (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit)) (Measure.dirac ()) := by
  intro hm
  have h := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  have h2 : (0 : ℝ) = -c := by simpa using h
  exact hc (by linarith)

/-- A constant process at a point of nonzero drift is not a solution. -/
theorem not_solution_const (b : ℝ → ℝ) (c : ℝ) (hb : b c ≠ 0) :
    ¬ IsWrightFisherDriftSolution b (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
      (Measure.dirac ()) (fun _ _ => c) := by
  rintro ⟨-, -, -, hm⟩
  have h := hm id contDiff_id
  have hgen : diffusionGenerator b (fun x => x * (1 - x)) id c = b c := by
    simp [diffusionGenerator]
  refine not_martingale_linear (b c) hb ?_
  convert h using 2 with t ω
  simp [hgen]

/-- Negative example: with selection, a process frozen at `1 / 2` is no sweep solution. -/
example (h : ℝ) :
    ¬ IsWrightFisherDriftSolution (sweepDrift 1 h) ⊤ (Measure.dirac ())
      (fun _ _ => (1 / 2 : ℝ)) :=
  not_solution_const _ _ (by
    rw [show sweepDrift 1 h (1 / 2) = 1 / 8 by simp only [sweepDrift]; ring]
    norm_num)

/-- Negative example: the conditioned process cannot stay at `0`, where its drift is `1`. -/
example (α h : ℝ) :
    ¬ IsWrightFisherDriftSolution (conditionedSweepDrift α h) ⊤ (Measure.dirac ())
      (fun _ _ => (0 : ℝ)) :=
  not_solution_const _ _ (by simp [conditionedSweepDrift])

/-- At `h = 1 / 2` the sweep martingale problem is the genic Wright–Fisher one. -/
example : IsWrightFisherDriftSolution (sweepDrift 2 (1 / 2)) ⊤ (Measure.dirac ())
      (fun _ _ => (1 : ℝ)) ↔
    MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess.IsWrightFisherSolution
      1 ⊤ (Measure.dirac ()) (fun _ _ => (1 : ℝ)) := by
  rw [isWrightFisherDriftSolution_half_iff]
  norm_num

/-- A path reaching `1` at time `1` has fixation time `1`. -/
example : fixationTime (fun (t : ℝ≥0) (_ : Unit) => min (t : ℝ) 1) () = 1 := by
  have hs : {t : ℝ≥0 | min (t : ℝ) 1 = 1} = Ici 1 := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · intro h
      exact_mod_cast min_eq_right_iff.1 h
    · intro h
      exact min_eq_right (by exact_mod_cast h)
  simp only [fixationTime, hs, csInf_Ici]

/-- Negative example: a path never at `1` gets the junk fixation time `0`. -/
example : fixationTime (fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) () = 0 := by
  simp [fixationTime]

/-! ### The structured coalescent -/

/-- Two beneficial lineages merge at rate `1 / x`, two wild-type ones at rate `1 / (1 - x)`,
and a beneficial lineage of two recombines out at rate `2 ρ (1 - x)`. -/
example (ρ x : ℝ) :
    coalescentRate ρ x (2, 0) (1, 0) = 1 / x ∧ coalescentRate ρ x (0, 2) (0, 1) = 1 / (1 - x) ∧
      coalescentRate ρ x (2, 0) (1, 1) = 2 * ρ * (1 - x) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coalescentRate, Nat.choose]

/-- Negative example: two lineages cannot both disappear in one event. -/
example (ρ x : ℝ) : coalescentRate ρ x (2, 0) (0, 0) = 0 := by simp [coalescentRate]

/-- A single lineage recombines out at rate `ρ (1 - x)`. -/
example (ρ : ℝ) : coalescentRate ρ (1 / 4) (1, 0) (0, 1) = 3 / 4 * ρ := by
  rw [(coalescentRate_single ρ _).1]
  ring

/-- Without recombination a lineage never leaves the beneficial background. -/
example (T β : ℝ) (x : ℝ → ℝ) : lineageBeneficialProb 0 T x β = 1 := by
  simp [lineageBeneficialProb]

/-- Negative example: along a path at frequency `0`, a lineage stays with probability
`e^{-ρβ} < 1`. -/
example (T : ℝ) : lineageBeneficialProb 1 T (fun _ => 0) 1 < 1 := by
  simp only [lineageBeneficialProb, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]
  rw [← exp_zero]
  exact exp_lt_exp.2 (by norm_num)

/-- Along a path fixed at `1`, a lineage stays in the beneficial background. -/
example (ρ T β : ℝ) (hρ : ρ ≠ 0) : lineageBeneficialProb ρ T (fun _ => 1) β = 1 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) β, HasDerivAt (fun r => exp (ρ * r) / ρ) (exp (ρ * r) * 1) r := by
    intro r _
    have := (((hasDerivAt_id' r).const_mul ρ).exp).div_const ρ
    convert this using 1
    field_simp
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r : ℝ => exp (ρ * r) * 1).intervalIntegrable _ _)
  simp only [lineageBeneficialProb]
  rw [hI]
  have hk : exp (-(ρ * β)) * exp (ρ * β) = 1 := by rw [← exp_add]; simp
  field_simp
  simp only [mul_zero, exp_zero]
  linear_combination hk

/-- The single-lineage probability starts at `1`. -/
example (ρ T : ℝ) : lineageBeneficialProb ρ T (fun t => t) 0 = 1 :=
  (hasDerivAt_lineageBeneficialProb ρ T continuous_id).1

/-! ### The diffusion conditioned to explode -/

/-- The Gaussian scale function vanishes at `0` and is at most `x` for `x ≥ 0`. -/
example : explosionScale 0 = 0 ∧ explosionScale 1 ≤ 1 := by
  refine ⟨by simp [explosionScale], ?_⟩
  have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((by fun_prop : Continuous fun ξ : ℝ => exp (-ξ ^ 2)).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (1 : ℝ))) fun ξ _ => by
      rw [exp_le_one_iff]; nlinarith [sq_nonneg ξ]
  simpa [explosionScale] using this

/-- The Gaussian scale function tends to `√π / 2`. -/
example : Tendsto explosionScale atTop (𝓝 (√π / 2)) := tendsto_explosionScale

/-- Negative example: the Green function vanishes at `ξ = 0`, where `S^Y(0) = 0`. -/
example : explosionGreen 0 0 = 0 := by simp [explosionGreen, explosionScale]

/-- Above the starting point the Green function does not depend on it. -/
example (x ξ : ℝ) (h : x ≤ ξ) (h0 : 0 ≤ ξ) : explosionGreen x ξ = explosionGreen 0 ξ := by
  simp [explosionGreen, h, h0]

/-- The Green integral of `Y*` is nonnegative. -/
example : 0 ≤ meanExplosionTime := by
  refine setIntegral_nonneg measurableSet_Ioi fun ξ hξ => ?_
  have hξ' : (0 : ℝ) < ξ := hξ
  have hS : 0 ≤ explosionScale ξ :=
    intervalIntegral.integral_nonneg hξ'.le fun _ _ => (exp_pos _).le
  have hT : 0 ≤ ∫ η in Ioi ξ, exp (-η ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  simp only [explosionGreen, hξ'.le, ↓reduceIte]
  positivity

/-- The explosion drift is `1` at `0`. -/
example : explosionDrift 0 = 1 := by simp [explosionDrift]

/-- Negative example: away from `0` the explosion drift exceeds `y²`. -/
example : explosionDrift 1 ≠ 1 := by
  have hS : 0 < explosionScale 1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun ξ : ℝ => exp (-ξ ^ 2)).intervalIntegrable _ _)
      (fun _ _ => exp_pos _) one_pos
  have : 0 < 1 * exp (-1 ^ 2) / explosionScale 1 := by positivity
  simp only [explosionDrift, one_ne_zero, ↓reduceIte, one_pow]
  intro h
  simp only [one_pow] at this
  linarith

/-- Test functions vanish at `∞` and agree with `f` at finite points. -/
example (f : ℝ → ℝ) : extendTest f ⊤ = 0 ∧ extendTest f 2 = f 2 := by
  refine ⟨by simp [extendTest], ?_⟩
  simp [extendTest]

/-- A process sitting at `∞` solves the martingale problem for `Y*`. -/
example : IsExplodingSolution (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
    (Measure.dirac ()) (fun _ _ => (⊤ : ℝ≥0∞)) := by
  refine ⟨fun _ => continuous_const, fun _ => stronglyMeasurable_const,
    fun _ _ _ _ _ => rfl, fun f _ _ => ?_⟩
  have hz : (fun (t : ℝ≥0) (_ : Unit) => extendTest f ⊤ - extendTest f ⊤ -
      ∫ s in (0 : ℝ)..(t : ℝ),
        extendTest (diffusionGenerator explosionDrift (fun y => y) f) ⊤) = 0 := by
    funext t ω
    simp [extendTest]
  rw [hz]
  exact martingale_zero (E := ℝ) _ _

/-- Negative example: `Y*` cannot stay at `0`, where its drift is `1`. -/
example : ¬ IsExplodingSolution (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
    (Measure.dirac ()) (fun _ _ => (0 : ℝ≥0∞)) := by
  rintro ⟨-, -, -, hm⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set f : ℝ → ℝ := fun y => y * φ y with hf
  have hfd : ContDiff ℝ 2 f := contDiff_id.mul φ.contDiff
  have hfc : HasCompactSupport f := φ.hasCompactSupport.mul_left
  have hloc : f =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with y hy
    simp [hf, φ.one_of_mem_closedBall hy]
  have hd : deriv f 0 = 1 := by rw [hloc.deriv_eq]; simp
  have hgen : diffusionGenerator explosionDrift (fun y => y) f 0 = 1 := by
    simp [diffusionGenerator, hd, explosionDrift]
  have h := hm f hfd hfc
  refine not_martingale_linear 1 one_ne_zero ?_
  convert h using 2 with t ω
  simp [extendTest, hgen]

/-- A path exploding at time `1` has explosion time `1`; a path at `∞` from the start has `0`. -/
example : explosionTime (fun (t : ℝ≥0) (_ : Unit) => if 1 ≤ t then (⊤ : ℝ≥0∞) else 0) () = 1 ∧
    explosionTime (fun (_ : ℝ≥0) (_ : Unit) => (⊤ : ℝ≥0∞)) () = 0 := by
  constructor
  · have hs : {t : ℝ≥0 | (if 1 ≤ t then (⊤ : ℝ≥0∞) else 0) = ⊤} = Ici 1 := by
      ext t
      by_cases ht : 1 ≤ t <;> simp [ht]
    simp only [explosionTime, hs, csInf_Ici]
  · simp [explosionTime]

/-! ### Catalan's constant -/

/-- `8 / 9 ≤ c_cat ≤ 1`. -/
example : catalanConstant ∈ Icc (8 / 9 : ℝ) 1 := catalanConstant_mem_Icc

/-- Negative example: `c_cat ≠ 1`, since `c_cat ≤ 1 - 1 / 9 + 1 / 25`. -/
example : catalanConstant ≠ 1 := by
  set f : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) + 1) ^ 2 with hf
  have hfa : Antitone f := by
    intro a b hab
    simp only [hf]
    apply one_div_le_one_div_of_le (by positivity)
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  have hl : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1) ^ i * f i) atTop
      (𝓝 catalanConstant) := by
    refine summable_catalan.hasSum.tendsto_sum_nat.congr fun n =>
      Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    ring
  have h := hfa.tendsto_le_alternating_series hl 1
  simp only [hf, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  intro h1
  linarith

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweep
