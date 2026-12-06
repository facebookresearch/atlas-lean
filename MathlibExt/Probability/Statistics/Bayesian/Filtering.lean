/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.Lemmas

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
The joint law is defined by sampling from these kernels, retaining the full observation
history and the current state. Its factorizations identify the prediction and update kernels
as versions of the conditional laws. The Gaussian specialization is not formalized here.

Reference: S. Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press,
2013, §§4.1–4.2, Definition 4.1, Properties 4.1–4.2, and Theorem 4.1 (equations (4.11)–(4.13)).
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

/-- **Prediction equation.** If `d` is jointly measurable, composing `prior` with the kernel
having transition density `d` relative to `ν` yields a law with density `prediction prior d`
relative to `ν`. The prior and reference measures are s-finite. -/
theorem comp_withDensity_eq_prediction (prior : Measure X) [SFinite prior]
    (ν : Measure Y) [SFinite ν] {d : X → Y → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) :
    (Kernel.const X ν).withDensity d ∘ₘ prior = ν.withDensity (prediction prior d) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), MeasureTheory.withDensity_apply _ hs]
  simp only [Kernel.withDensity_apply' _ hd, Kernel.const_apply, prediction]
  exact lintegral_lintegral_swap hd.aemeasurable

omit [MeasurableSpace Y] in
/-- For a fixed `y`, if `p` and the transition column `x ↦ d x y` are measurable, the
prediction from `μ.withDensity p` is the integral of `x ↦ p x * d x y` against `μ`. -/
theorem prediction_withDensity (μ : Measure X) {p : X → ℝ≥0∞} (hp : Measurable p)
    {d : X → Y → ℝ≥0∞} (y : Y) (hd : Measurable (fun x => d x y)) :
    prediction (μ.withDensity p) d y = ∫⁻ x, p x * d x y ∂μ := by
  exact lintegral_withDensity_eq_lintegral_mul μ hp hd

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
/-- If the evidence is nonzero and finite, the updated measure has mass one. -/
theorem isProbabilityMeasure_updatedLaw (n : ℕ) (predicted : Measure X) (y : Y)
    (h₀ : M.evidence n predicted y ≠ 0) (hfin : M.evidence n predicted y ≠ ⊤) :
    IsProbabilityMeasure (M.updatedLaw n predicted y) := by
  constructor
  rw [updatedLaw, smul_apply, smul_eq_mul, weightedUpdate_univ]
  exact ENNReal.inv_mul_cancel h₀ hfin

omit [SFinite μ] [SFinite ν] in
/-- If the predictive law has measurable density `p`, the evidence at `y` is the
integral of `p` times the likelihood of `y` against the state reference measure. -/
theorem evidence_withDensity (n : ℕ) {p : X → ℝ≥0∞} (hp : Measurable p) (y : Y) :
    M.evidence n (μ.withDensity p) y = ∫⁻ x, p x * M.observation n x y ∂μ :=
  prediction_withDensity μ hp y (Measurable.of_uncurry_right (M.observation_measurable n))

omit [SFinite μ] [SFinite ν] in
/-- **Update equation.** For a prediction with measurable density `p`, the updated measure
has density `p` times the likelihood times the inverse evidence, using totalized `ℝ≥0∞`
operations. This is a normalized probability density when the evidence is finite and nonzero. -/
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
/-- **Bayesian conditioning.** For a finite predicted measure, the joint law of the next
state and its observation on a measurable rectangle integrates the normalized state updates
against the observation law. Zero-evidence observations contribute no mass, and infinite
evidence occurs only on a reference-null set. -/
theorem joint_apply_prod_eq_lintegral_updatedLaw (n : ℕ) (predicted : Measure X)
    [IsFiniteMeasure predicted] {U : Set X} {V : Set Y}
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
  have hm : (∫⁻ y, M.evidence n predicted y ∂ν) = predicted Set.univ := by
    have h := congrArg (fun m : Measure Y => m Set.univ)
      (M.observationLaw_eq_withDensity n predicted)
    simpa [MeasureTheory.withDensity_apply _ MeasurableSet.univ] using h.symm
  have hfinite : ∀ᵐ y ∂ν, M.evidence n predicted y < ⊤ := ae_lt_top he (by
    rw [hm]
    exact measure_ne_top predicted Set.univ)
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

section HistoryKernels

variable {H : Type*} [MeasurableSpace H]

omit [SFinite μ] [SFinite ν] in
/-- The normalized update of a predicted kernel is measurable jointly in the existing history
and the new observation. Null or infinite evidence gives a zero row. -/
noncomputable def updatedKernel (n : ℕ) (π : Kernel H X) [IsSFiniteKernel π] :
    Kernel (H × Y) X where
  toFun hy := M.updatedLaw n (π hy.1) hy.2
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    let κ : Kernel (H × Y) X := π.comap Prod.fst measurable_fst
    have hm : Measurable (Function.uncurry (fun (hy : H × Y) x => M.observation n x hy.2)) :=
      (M.observation_measurable n).comp (measurable_snd.prodMk measurable_fst.snd)
    have he := Measurable.lintegral_kernel_prod_right (κ := κ) hm
    have hw := Measurable.setLIntegral_kernel_prod_right (κ := κ) hm hU
    simp only [updatedLaw, weightedUpdate, smul_apply, smul_eq_mul,
      MeasureTheory.withDensity_apply _ hU]
    exact he.inv.mul hw

omit [SFinite μ] [SFinite ν] in
@[simp] theorem updatedKernel_apply (n : ℕ) (π : Kernel H X) [IsSFiniteKernel π]
    (hy : H × Y) : M.updatedKernel n π hy = M.updatedLaw n (π hy.1) hy.2 := rfl

omit [SFinite μ] [SFinite ν] in
instance isFiniteKernel_updatedKernel (n : ℕ) (π : Kernel H X) [IsSFiniteKernel π] :
    IsFiniteKernel (M.updatedKernel n π) := by
  refine ⟨1, ENNReal.one_lt_top, fun hy => ?_⟩
  simp only [updatedKernel_apply, updatedLaw, smul_apply, smul_eq_mul, weightedUpdate_univ]
  let e := M.evidence n (π hy.1) hy.2
  change e⁻¹ * e ≤ 1
  by_cases hz : e = 0
  · simp [hz]
  by_cases ht : e = ⊤
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel hz ht]

omit [SFinite μ] in
/-- For a fixed history, the normalized rows disintegrate the joint state and observation law. -/
theorem observation_disintegration (n : ℕ) (π : Kernel H X) [IsFiniteKernel π] (h : H) :
    ((π h) ⊗ₘ M.observationKernel n).map Prod.swap =
      (M.observationKernel n ∘ₘ π h) ⊗ₘ
        (M.updatedKernel n π).comap (fun y => (h, y)) measurable_prodMk_left := by
  apply Measure.ext_prod
  intro V U hV hU
  rw [Measure.map_apply measurable_swap (hV.prod hU)]
  have hswap : Prod.swap ⁻¹' (V ×ˢ U) = U ×ˢ V := by
    ext p
    exact and_comm
  rw [hswap, Measure.compProd_apply_prod hV hU]
  exact M.joint_apply_prod_eq_lintegral_updatedLaw n (π h) hU hV

/-- Extend the history by drawing an observation from the current state, retaining that state.
The law is defined by sampling, independently of the normalized update. -/
noncomputable def appendObservation (n : ℕ) (joint : Measure (H × X)) : Measure ((H × Y) × X) :=
  (joint ⊗ₘ (M.observationKernel n).comap Prod.snd measurable_snd).map
    (fun p => ((p.1.1, p.2), p.1.2))

omit [SFinite μ] in
private theorem observation_kernel_factor (n : ℕ) (π : Kernel H X) [IsFiniteKernel π] :
    (π ⊗ₖ (M.observationKernel n).comap Prod.snd measurable_snd).map Prod.swap =
      (M.observationKernel n ∘ₖ π) ⊗ₖ M.updatedKernel n π := by
  ext h s hs
  rw [Kernel.map_apply _ measurable_swap, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.compProd_apply_eq_compProd_sectR, Kernel.comp_apply]
  exact congrArg (fun law : Measure (Y × X) => law s) (M.observation_disintegration n π h)

omit [SFinite μ] in
/-- Disintegration commutes with adjoining an observation to the full existing history. -/
theorem appendObservation_compProd (n : ℕ) (ρ : Measure H) [SFinite ρ]
    (π : Kernel H X) [IsFiniteKernel π] :
    M.appendObservation n (ρ ⊗ₘ π) =
      (ρ ⊗ₘ (M.observationKernel n ∘ₖ π)) ⊗ₘ M.updatedKernel n π := by
  let κ := π ⊗ₖ (M.observationKernel n).comap Prod.snd measurable_snd
  let swap : H × (X × Y) → H × (Y × X) := Prod.map id Prod.swap
  let assoc : H × (Y × X) ≃ᵐ (H × Y) × X := MeasurableEquiv.prodAssoc.symm
  let rotate : (H × X) × Y → (H × Y) × X := fun p => ((p.1.1, p.2), p.1.2)
  have hs : Measurable swap := by fun_prop
  have hr : Measurable rotate := by fun_prop
  change ((ρ ⊗ₘ π) ⊗ₘ (M.observationKernel n).comap Prod.snd measurable_snd).map rotate = _
  calc
    _ = ((ρ ⊗ₘ κ).map swap).map assoc := by
      rw [← Measure.compProd_assoc, Measure.map_map hr MeasurableEquiv.prodAssoc.symm.measurable,
        Measure.map_map assoc.measurable hs]
      rfl
    _ = (ρ ⊗ₘ κ.map Prod.swap).map assoc := by
      rw [Measure.compProd_map measurable_swap]
    _ = _ := by
      rw [show κ.map Prod.swap = _ from M.observation_kernel_factor n π]
      exact Measure.compProd_assoc

omit [SFinite μ] in
/-- The new history marginal is obtained by drawing the next observation from the predictive
kernel. This identity comes from the sampling law, not from assuming normalized rows. -/
theorem appendObservation_fst_compProd (n : ℕ) (ρ : Measure H) [SFinite ρ]
    (π : Kernel H X) [IsFiniteKernel π] :
    (M.appendObservation n (ρ ⊗ₘ π)).fst = ρ ⊗ₘ (M.observationKernel n ∘ₖ π) := by
  let κ := π ⊗ₖ (M.observationKernel n).comap Prod.snd measurable_snd
  let rotate : (H × X) × Y → (H × Y) × X := fun p => ((p.1.1, p.2), p.1.2)
  have hr : Measurable rotate := by fun_prop
  have hκ : κ.map Prod.snd = M.observationKernel n ∘ₖ π := by
    ext h V hV
    rw [Kernel.map_apply _ measurable_snd]
    change ((κ h).snd) V = _
    rw [show κ h = (π h) ⊗ₘ M.observationKernel n from
      Kernel.compProd_apply_eq_compProd_sectR _ _ h, Measure.snd_compProd, Kernel.comp_apply]
  change (((ρ ⊗ₘ π) ⊗ₘ (M.observationKernel n).comap Prod.snd measurable_snd).map rotate).map
    Prod.fst = _
  calc
    _ = (ρ ⊗ₘ κ).map (Prod.map id Prod.snd) := by
      rw [← Measure.compProd_assoc, Measure.map_map measurable_fst hr,
        Measure.map_map (measurable_fst.comp hr) MeasurableEquiv.prodAssoc.symm.measurable]
      rfl
    _ = _ := by rw [← Measure.compProd_map measurable_snd, hκ]

/-- Advance the state by the model's transition and retain the previous observations. -/
noncomputable def advanceState (n : ℕ) (joint : Measure (H × X)) : Measure (H × X) :=
  (Kernel.id ∥ₖ M.transitionKernel n) ∘ₘ joint

omit [SFinite ν] in
/-- Prediction takes the Chapman–Kolmogorov composition at each history. -/
theorem advanceState_compProd (n : ℕ) (ρ : Measure H) (κ : Kernel H X)
    [IsSFiniteKernel κ] :
    M.advanceState n (ρ ⊗ₘ κ) = ρ ⊗ₘ (M.transitionKernel n ∘ₖ κ) :=
  Measure.parallelComp_comp_compProd

end HistoryKernels

/-- Iterate prediction and update from the prior. Observation `n` updates state `n + 1`.
At the prefix `History.ofSequence observed n`, this is the kernel row in
`filterKernel_ofSequence`; `jointHistory_eq_compProd` identifies that kernel as a version
of the conditional law given the first `n` observations. -/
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

/-- A history of `n` observations in chronological order, with the latest one on the right. -/
def History (Y : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => History Y n × Y

instance instMeasurableSpaceHistory (Y : Type*) [MeasurableSpace Y] :
    (n : ℕ) → MeasurableSpace (History Y n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => by
    change MeasurableSpace (History Y n × Y)
    letI : MeasurableSpace (History Y n) := instMeasurableSpaceHistory Y n
    exact inferInstance

/-- The empty observation history. -/
def History.empty (Y : Type*) : History Y 0 := PUnit.unit

/-- Restrict a sequence of observations, indexed from zero, to its first `n` entries. -/
def History.ofSequence (observed : ℕ → Y) : (n : ℕ) → History Y n
  | 0 => History.empty Y
  | n + 1 => (ofSequence observed n, observed n)

namespace DensityModel

variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] (M : DensityModel μ ν)

/-- The joint history/state law under the generative model. Each step draws the next state
from the current state, then draws the next observation from that new state. Earlier latent
states are marginalized as we go, while every earlier observation is retained. -/
noncomputable def jointHistory : (n : ℕ) → Measure (History Y n × X) :=
  Nat.rec (motive := fun n => Measure (History Y n × X))
    (Measure.dirac (History.empty Y) ⊗ₘ Kernel.const (History Y 0) M.priorLaw)
    (fun n last => M.appendObservation n (M.advanceState n last))

omit [SFinite μ] in
private theorem isProbabilityMeasure_appendObservation (n : ℕ) {H : Type*} [MeasurableSpace H]
    (joint : Measure (H × X)) [IsProbabilityMeasure joint] :
    IsProbabilityMeasure (M.appendObservation n joint) := by
  unfold appendObservation
  rw [Measure.isProbabilityMeasure_map_iff (by fun_prop)]
  infer_instance

instance isProbabilityMeasure_jointHistory (n : ℕ) : IsProbabilityMeasure (M.jointHistory n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac (History.empty Y) ⊗ₘ
      Kernel.const (History Y 0) M.priorLaw)
    have h₀ : IsProbabilityMeasure (Measure.dirac (History.empty Y)) :=
      ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩
    have hκ : IsMarkovKernel (Kernel.const (History Y 0) M.priorLaw) :=
      ⟨fun _ => by rw [Kernel.const_apply]; infer_instance⟩
    constructor
    rw [Measure.compProd_apply_univ]
    exact h₀.measure_univ
  | succ n ih =>
    change IsProbabilityMeasure (M.appendObservation n (M.advanceState n (M.jointHistory n)))
    have : IsProbabilityMeasure (M.advanceState n (M.jointHistory n)) := by
      unfold advanceState
      infer_instance
    exact M.isProbabilityMeasure_appendObservation n _

/-- The actual law of the observed history, obtained by taking a marginal of the sampling law. -/
noncomputable def observationHistoryLaw (n : ℕ) : Measure (History Y n) :=
  (M.jointHistory n).fst

instance (n : ℕ) : IsProbabilityMeasure (M.observationHistoryLaw n) := by
  change IsProbabilityMeasure ((M.jointHistory n).map Prod.fst)
  infer_instance

private noncomputable def filterKernelData : (n : ℕ) →
    {κ : Kernel (History Y n) X // IsFiniteKernel κ} :=
  Nat.rec (motive := fun n => {κ : Kernel (History Y n) X // IsFiniteKernel κ})
    ⟨Kernel.const (History Y 0) M.priorLaw, inferInstance⟩
    (fun n last => by
      letI : IsFiniteKernel last.val := last.property
      exact ⟨M.updatedKernel n (M.transitionKernel n ∘ₖ last.val),
        M.isFiniteKernel_updatedKernel n (M.transitionKernel n ∘ₖ last.val)⟩)

/-- The finite kernel produced by the Bayesian recursion. Impossible observations have
zero rows, so this kernel need not be Markov at every history. -/
@[no_expose] noncomputable def filterKernel (n : ℕ) : Kernel (History Y n) X :=
  (filterKernelData M n).val

instance (n : ℕ) : IsFiniteKernel (M.filterKernel n) := (filterKernelData M n).property

/-- Prediction before seeing observation `n`, conditional on the first `n` observations. -/
noncomputable def predictKernel (n : ℕ) : Kernel (History Y n) X :=
  M.transitionKernel n ∘ₖ M.filterKernel n

instance (n : ℕ) : IsFiniteKernel (M.predictKernel n) := by
  unfold predictKernel
  infer_instance

omit [SFinite ν] in
@[simp] theorem filterKernel_zero (h : History Y 0) :
    M.filterKernel 0 h = M.priorLaw := by
  unfold filterKernel filterKernelData
  rfl

omit [SFinite ν] in
@[simp] theorem predictKernel_apply (n : ℕ) (h : History Y n) :
    M.predictKernel n h = M.predictedLaw n (M.filterKernel n h) :=
  Kernel.comp_apply _ _ _

omit [SFinite ν] in
@[simp] theorem filterKernel_succ (n : ℕ) (h : History Y n) (y : Y) :
    M.filterKernel (n + 1) (h, y) = M.updatedLaw n (M.predictKernel n h) y := by
  unfold filterKernel filterKernelData predictKernel
  rfl

omit [SFinite ν] in
/-- Reading the finite history kernel at a sequence prefix gives the original recursion. -/
theorem filterKernel_ofSequence (observed : ℕ → Y) (n : ℕ) :
    M.filterKernel n (History.ofSequence observed n) = M.filteringLaw observed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show History.ofSequence observed (n + 1) = (History.ofSequence observed n, observed n)
      from rfl, filterKernel_succ, predictKernel_apply, ih, filteringLaw_succ]

/-- The Bayesian update is a version of conditioning on the whole observation history:
the independently constructed joint sampling law factors into its observation marginal
and the recursion kernel. -/
theorem jointHistory_eq_compProd (n : ℕ) :
    M.jointHistory n = M.observationHistoryLaw n ⊗ₘ M.filterKernel n := by
  induction n with
  | zero =>
    change Measure.dirac (History.empty Y) ⊗ₘ Kernel.const (History Y 0) M.priorLaw =
      (Measure.dirac (History.empty Y) ⊗ₘ Kernel.const (History Y 0) M.priorLaw).fst ⊗ₘ
        Kernel.const (History Y 0) M.priorLaw
    rw [Measure.fst_compProd]
  | succ n ih =>
    have hpred : M.advanceState n (M.jointHistory n) =
        M.observationHistoryLaw n ⊗ₘ M.predictKernel n := by
      rw [ih, M.advanceState_compProd]
      rfl
    have hmarg : M.observationHistoryLaw (n + 1) =
        M.observationHistoryLaw n ⊗ₘ (M.observationKernel n ∘ₖ M.predictKernel n) := by
      change (M.appendObservation n (M.advanceState n (M.jointHistory n))).fst = _
      rw [hpred, M.appendObservation_fst_compProd]
    change M.appendObservation n (M.advanceState n (M.jointHistory n)) = _
    rw [hpred, M.appendObservation_compProd, hmarg]
    rfl

/-- Before seeing the new observation, the predicted joint law factors through the same
history marginal and the transition applied to its filtering kernel. -/
theorem predictedHistory_eq_compProd (n : ℕ) :
    M.advanceState n (M.jointHistory n) = M.observationHistoryLaw n ⊗ₘ M.predictKernel n := by
  rw [M.jointHistory_eq_compProd, M.advanceState_compProd]
  rfl

omit [SFinite ν] in
/-- The predictive density is the transition density integrated against the previous
filtering distribution at that history. -/
theorem predictKernel_eq_withDensity (n : ℕ) (h : History Y n) :
    M.predictKernel n h =
      μ.withDensity (prediction (M.filterKernel n h) (M.transition n)) := by
  rw [predictKernel_apply, M.predictedLaw_eq_withDensity]

omit [SFinite ν] in
/-- The next filtering density is the predictive density times the likelihood, divided by
its integral. This formula uses the totalized convention on observations of zero or
infinite evidence. -/
theorem filterKernel_succ_eq_withDensity (n : ℕ) (h : History Y n) (y : Y) :
    M.filterKernel (n + 1) (h, y) = μ.withDensity (fun x =>
      (M.evidence n (M.predictKernel n h) y)⁻¹ *
        (prediction (M.filterKernel n h) (M.transition n) x * M.observation n x y)) := by
  rw [filterKernel_succ]
  let p := prediction (M.filterKernel n h) (M.transition n)
  have hp : Measurable p := measurable_prediction _ (M.transition_measurable n)
  have hpred : M.predictKernel n h = μ.withDensity p := M.predictKernel_eq_withDensity n h
  rw [hpred, M.updatedLaw_withDensity n hp y]

/-- **Bayesian filtering equations.** The full-history conditional laws of the current and
next states are witnesses to the two factorizations of the generative laws. The prediction has
the Chapman–Kolmogorov density, and the update has the likelihood-weighted density divided by
its evidence. Whenever that evidence is nonzero and finite, the update is a probability law.
At time zero the filter is the prior (`filterKernel_zero`). -/
theorem bayesian_filtering_equations (n : ℕ) (h : History Y n) (y : Y) :
    M.jointHistory n = M.observationHistoryLaw n ⊗ₘ M.filterKernel n ∧
    M.advanceState n (M.jointHistory n) = M.observationHistoryLaw n ⊗ₘ M.predictKernel n ∧
    M.jointHistory (n + 1) = M.observationHistoryLaw (n + 1) ⊗ₘ M.filterKernel (n + 1) ∧
    M.predictKernel n h = μ.withDensity (prediction (M.filterKernel n h) (M.transition n)) ∧
    M.filterKernel (n + 1) (h, y) = μ.withDensity (fun x =>
      (M.evidence n (M.predictKernel n h) y)⁻¹ *
        (prediction (M.filterKernel n h) (M.transition n) x * M.observation n x y)) ∧
    (M.evidence n (M.predictKernel n h) y ≠ 0 →
      M.evidence n (M.predictKernel n h) y ≠ ⊤ →
      IsProbabilityMeasure (M.filterKernel (n + 1) (h, y))) := by
  refine ⟨M.jointHistory_eq_compProd n, M.predictedHistory_eq_compProd n,
    M.jointHistory_eq_compProd (n + 1), M.predictKernel_eq_withDensity n h,
    M.filterKernel_succ_eq_withDensity n h y, fun h₀ hfin => ?_⟩
  rw [filterKernel_succ]
  exact M.isProbabilityMeasure_updatedLaw n _ y h₀ hfin

end DensityModel
end ProbabilityTheory.BayesianFiltering
