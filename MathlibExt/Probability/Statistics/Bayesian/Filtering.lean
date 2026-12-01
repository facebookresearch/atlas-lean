/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Bayesian filtering with transition and observation densities

A state's predictive law is obtained by composing the previous filtering law with the
transition kernel. Its density at a state is the integral of the transition density at
that state against the previous law. Multiplication by the likelihood of the new
observation gives the joint density slice; normalization gives the filtering density.
The update is a probability law when the normalizer is finite and nonzero.

The measures used for the state and the observations are parameters, so the same
formulas use sums when those measures are counting measures. Time step `k` carries the
transition from state `k` to state `k + 1` and the observation at state `k + 1`.
We prove a one-step conditioning identity and define its iteration. We do not identify
that iteration with conditioning on the entire observation history under a joint path law.

Reference: S. Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press,
2013, §§4.1–4.2, Definition 4.1 and Theorem 4.1 (equations (4.11)–(4.13)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.BayesianFiltering

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The density obtained by integrating each transition column against the prior law. -/
noncomputable def prediction (prior : Measure X) (d : X → Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∫⁻ x, d x y ∂prior

/-- The predictive density is measurable for a jointly measurable transition density. -/
theorem measurable_prediction (prior : Measure X) [SFinite prior] {d : X → Y → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) : Measurable (prediction prior d) :=
  hd.lintegral_prod_left

/-- **Prediction equation.** The composition of the prior and a kernel specified by a
transition density has density `prediction prior d` with respect to the target measure. -/
theorem comp_withDensity_eq_prediction (prior : Measure X) [SFinite prior]
    (ν : Measure Y) [SFinite ν] {d : X → Y → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) :
    (Kernel.const X ν).withDensity d ∘ₘ prior = ν.withDensity (prediction prior d) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), MeasureTheory.withDensity_apply _ hs]
  simp only [Kernel.withDensity_apply' _ hd, Kernel.const_apply, prediction]
  exact lintegral_lintegral_swap hd.aemeasurable

/-- Prediction written against a fixed reference measure instead of against the prior law. -/
theorem prediction_withDensity (μ : Measure X) {p : X → ℝ≥0∞} (hp : Measurable p)
    {d : X → Y → ℝ≥0∞} (hd : Measurable (Function.uncurry d)) (y : Y) :
    prediction (μ.withDensity p) d y = ∫⁻ x, p x * d x y ∂μ := by
  exact lintegral_withDensity_eq_lintegral_mul μ hp (Measurable.of_uncurry_right hd)

/-- Time-varying state-space model in density form. A transition depends on the last state
alone, and a measurement depends on the current state alone. The initial state, each
transition row, and each measurement row have total mass one. -/
structure DensityModel (μ : Measure X) (ν : Measure Y) where
  /-- Density of the initial state with respect to `μ`. -/
  prior : X → ℝ≥0∞
  /-- Density of the next state given the previous one, with respect to `μ`. -/
  transition : ℕ → X → X → ℝ≥0∞
  /-- Density of the observation given the next state, with respect to `ν`. -/
  observation : ℕ → X → Y → ℝ≥0∞
  /-- Measurability of the prior. -/
  prior_measurable : Measurable prior
  /-- Joint measurability of the transition densities. -/
  transition_measurable : ∀ n, Measurable (Function.uncurry (transition n))
  /-- Joint measurability of the observation densities. -/
  observation_measurable : ∀ n, Measurable (Function.uncurry (observation n))
  /-- The prior is normalized. -/
  prior_mass : ∫⁻ x, prior x ∂μ = 1
  /-- Every transition row is normalized. -/
  transition_mass : ∀ n x, ∫⁻ z, transition n x z ∂μ = 1
  /-- Every observation row is normalized. -/
  observation_mass : ∀ n x, ∫⁻ y, observation n x y ∂ν = 1

namespace DensityModel

variable {μ : Measure X} {ν : Measure Y} (M : DensityModel μ ν)

/-- Initial state law. -/
noncomputable def priorLaw : Measure X := μ.withDensity M.prior

instance : IsProbabilityMeasure M.priorLaw := by
  constructor
  rw [priorLaw, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact M.prior_mass

variable [SFinite μ] [SFinite ν]

/-- The transition kernel whose rows have the model's transition density. -/
noncomputable def transitionKernel (n : ℕ) : Kernel X X :=
  (Kernel.const X μ).withDensity (M.transition n)

instance (n : ℕ) : IsMarkovKernel (M.transitionKernel n) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [transitionKernel, Kernel.withDensity_apply' _ (M.transition_measurable n),
    Kernel.const_apply, Measure.restrict_univ]
  exact M.transition_mass n x

/-- The observation kernel whose rows have the model's likelihood density. -/
noncomputable def observationKernel (n : ℕ) : Kernel X Y :=
  (Kernel.const X ν).withDensity (M.observation n)

instance (n : ℕ) : IsMarkovKernel (M.observationKernel n) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [observationKernel, Kernel.withDensity_apply' _ (M.observation_measurable n),
    Kernel.const_apply, Measure.restrict_univ]
  exact M.observation_mass n x

/-- The next state law before incorporating the current observation. -/
noncomputable def predictedLaw (n : ℕ) (prior : Measure X) : Measure X :=
  M.transitionKernel n ∘ₘ prior

instance (n : ℕ) (prior : Measure X) [IsProbabilityMeasure prior] :
    IsProbabilityMeasure (M.predictedLaw n prior) := by
  unfold predictedLaw
  infer_instance

omit [SFinite ν] in
/-- The density of the next state law is given by the prediction integral. -/
theorem predictedLaw_eq_withDensity (n : ℕ) (prior : Measure X) [SFinite prior] :
    M.predictedLaw n prior = μ.withDensity (prediction prior (M.transition n)) :=
  comp_withDensity_eq_prediction prior μ (M.transition_measurable n)

/-- The marginal density of a new observation under `predicted`. -/
noncomputable def evidence (n : ℕ) (predicted : Measure X) : Y → ℝ≥0∞ :=
  prediction predicted (M.observation n)

/-- The unnormalized state law after multiplying by the likelihood of observation `y`. -/
noncomputable def weightedUpdate (n : ℕ) (predicted : Measure X) (y : Y) : Measure X :=
  predicted.withDensity (fun x => M.observation n x y)

omit [SFinite μ] [SFinite ν] in
/-- The normalizer is the mass of the unnormalized update. -/
theorem weightedUpdate_univ (n : ℕ) (predicted : Measure X) (y : Y) :
    M.weightedUpdate n predicted y Set.univ = M.evidence n predicted y := by
  rw [weightedUpdate, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rfl

/-- The filtering law obtained by normalizing the likelihood-weighted prediction.
Probability assertions about this law require a finite, nonzero normalizer. -/
noncomputable def updatedLaw (n : ℕ) (predicted : Measure X) (y : Y) : Measure X :=
  (M.evidence n predicted y)⁻¹ • M.weightedUpdate n predicted y

omit [SFinite μ] [SFinite ν] in
/-- A well-defined update has probability mass one. -/
theorem isProbabilityMeasure_updatedLaw (n : ℕ) (predicted : Measure X) (y : Y)
    (h₀ : M.evidence n predicted y ≠ 0) (hfin : M.evidence n predicted y ≠ ⊤) :
    IsProbabilityMeasure (M.updatedLaw n predicted y) := by
  constructor
  rw [updatedLaw, smul_apply, smul_eq_mul, weightedUpdate_univ]
  exact ENNReal.inv_mul_cancel h₀ hfin

omit [SFinite μ] [SFinite ν] in
/-- The evidence density integrates the likelihood times the predictive density. -/
theorem evidence_withDensity (n : ℕ) {p : X → ℝ≥0∞} (hp : Measurable p) (y : Y) :
    M.evidence n (μ.withDensity p) y = ∫⁻ x, p x * M.observation n x y ∂μ :=
  prediction_withDensity μ hp (M.observation_measurable n) y

omit [SFinite μ] [SFinite ν] in
/-- **Update equation.** For a prediction with density `p`, the updated measure has density
`p` times the likelihood times the inverse evidence, using totalized `ℝ≥0∞` operations.
This is a normalized probability density when the evidence is finite and nonzero. -/
theorem updatedLaw_withDensity (n : ℕ) {p : X → ℝ≥0∞} (hp : Measurable p) (y : Y) :
    M.updatedLaw n (μ.withDensity p) y = μ.withDensity (fun x =>
      (M.evidence n (μ.withDensity p) y)⁻¹ * (p x * M.observation n x y)) := by
  have hl : Measurable (fun x => M.observation n x y) :=
    Measurable.of_uncurry_right (M.observation_measurable n)
  rw [updatedLaw, weightedUpdate, ← withDensity_mul μ hp hl,
    ← withDensity_smul _ (hp.mul hl)]
  rfl

omit [SFinite μ] in
/-- The law of the next observation has the evidence density. -/
theorem observationLaw_eq_withDensity (n : ℕ) (predicted : Measure X) [SFinite predicted] :
    M.observationKernel n ∘ₘ predicted = ν.withDensity (M.evidence n predicted) :=
  comp_withDensity_eq_prediction predicted ν (M.observation_measurable n)

omit [SFinite μ] in
/-- The likelihood-weighted updates integrate to the joint law on measurable rectangles,
with respect to the observation reference measure. A slice has mass `evidence`. -/
theorem joint_apply_prod_eq_lintegral_weightedUpdate (n : ℕ) (predicted : Measure X)
    [SFinite predicted] {U : Set X} {V : Set Y} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (predicted ⊗ₘ M.observationKernel n) (U ×ˢ V) =
      ∫⁻ y in V, M.weightedUpdate n predicted y U ∂ν := by
  rw [Measure.compProd_apply_prod hU hV]
  simp only [observationKernel, Kernel.withDensity_apply' _ (M.observation_measurable n),
    Kernel.const_apply, weightedUpdate, MeasureTheory.withDensity_apply _ hU]
  exact lintegral_lintegral_swap (M.observation_measurable n).aemeasurable

omit [SFinite μ] in
/-- **Bayesian conditioning.** On a measurable rectangle the joint law of the next state
and its observation integrates the normalized state updates against the observation law.
Zero-evidence observations contribute no mass; infinite evidence is reference-null. -/
theorem joint_apply_prod_eq_lintegral_updatedLaw (n : ℕ) (predicted : Measure X)
    [IsProbabilityMeasure predicted] {U : Set X} {V : Set Y}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (predicted ⊗ₘ M.observationKernel n) (U ×ˢ V) =
      ∫⁻ y in V, M.updatedLaw n predicted y U ∂(M.observationKernel n ∘ₘ predicted) := by
  have he : Measurable (M.evidence n predicted) :=
    measurable_prediction predicted (M.observation_measurable n)
  have hw : Measurable (fun y => M.weightedUpdate n predicted y U) := by
    simp only [weightedUpdate, MeasureTheory.withDensity_apply _ hU]
    exact (M.observation_measurable n).lintegral_prod_left
  have hg : Measurable (fun y => M.updatedLaw n predicted y U) := by
    simp only [updatedLaw, smul_apply, smul_eq_mul]
    exact he.inv.mul hw
  have hm : (∫⁻ y, M.evidence n predicted y ∂ν) = 1 := by
    have h := congrArg (fun m : Measure Y => m Set.univ)
      (M.observationLaw_eq_withDensity n predicted)
    simpa [MeasureTheory.withDensity_apply _ MeasurableSet.univ] using h.symm
  have hfinite : ∀ᵐ y ∂ν, M.evidence n predicted y < ⊤ := ae_lt_top he (by
    rw [hm]
    exact ENNReal.one_ne_top)
  rw [M.joint_apply_prod_eq_lintegral_weightedUpdate n predicted hU hV,
    M.observationLaw_eq_withDensity n predicted, restrict_withDensity hV,
    lintegral_withDensity_eq_lintegral_mul _ he hg]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfinite] with y hy
  have hmass := M.weightedUpdate_univ n predicted y
  by_cases he0 : M.evidence n predicted y = 0
  · have h0 : M.weightedUpdate n predicted y U = 0 :=
      le_antisymm ((measure_mono (Set.subset_univ U)).trans_eq (hmass.trans he0)) bot_le
    simp [h0, he0]
  · simp only [Pi.mul_apply, updatedLaw, smul_apply, smul_eq_mul, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel he0 hy.ne, one_mul]

/-- Iteration of prediction and conditioning, starting at the prior. Observation `n`
updates state `n + 1`. No conditional-law identification for the full history is asserted. -/
noncomputable def filteringLaw (observed : ℕ → Y) (n : ℕ) : Measure X :=
  Nat.rec M.priorLaw (fun k law => M.updatedLaw k (M.predictedLaw k law) (observed k)) n

omit [SFinite ν] in
/-- Before any observations, the recursion returns the prior. -/
@[simp] theorem filteringLaw_zero (observed : ℕ → Y) :
    M.filteringLaw observed 0 = M.priorLaw := rfl

omit [SFinite ν] in
/-- A filtering step first predicts the state, then updates with the next observation. -/
@[simp] theorem filteringLaw_succ (observed : ℕ → Y) (n : ℕ) :
    M.filteringLaw observed (n + 1) =
      M.updatedLaw n (M.predictedLaw n (M.filteringLaw observed n)) (observed n) := rfl

omit [SFinite ν] in
/-- A step of the recursion gives a probability measure when its own evidence is finite
and nonzero. -/
theorem isProbabilityMeasure_filteringLaw_succ (observed : ℕ → Y) (n : ℕ)
    (h₀ : M.evidence n (M.predictedLaw n (M.filteringLaw observed n)) (observed n) ≠ 0)
    (hfin : M.evidence n (M.predictedLaw n (M.filteringLaw observed n)) (observed n) ≠ ⊤) :
    IsProbabilityMeasure (M.filteringLaw observed (n + 1)) :=
  M.isProbabilityMeasure_updatedLaw n _ _ h₀ hfin

end DensityModel
end ProbabilityTheory.BayesianFiltering
