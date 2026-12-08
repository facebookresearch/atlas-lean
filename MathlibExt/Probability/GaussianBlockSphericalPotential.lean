/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the OpenAI math repository (`openai/math`):
`lean/ComparatorChallenges/GaussianInformation.lean`,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 145–182.
Project authors (formalization catalog preamble): OpenAI.
The source file has no separate copyright notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Basic
public import MathlibExt.Probability.ConditionalKernelInformation

/-!
# Spherical kernel potential and outgoing posterior laws

The reference law is normalized volume on the open Euclidean unit ball followed by radial
normalization. It is an ambient law, not a measure on the sphere subtype: radial normalization
sends zero to zero. The inverse-distance kernel uses extended nonnegative reals, so the diagonal
may contribute infinity. The potential subtracts the Bochner integral of the logarithm of the
real projection of the kernel integral from the real projection of the relative entropy. These
operations retain their usual totalizations; no integrability or coercivity is asserted.

A block appends independent Gaussian rows to an actual signal–state law and computes their
exact labels. For each destination, weight this enlarged law by the corresponding kernel atom,
then keep the same signal and record the destination. The posterior at a destination is its
signal component divided by its own mass; a zero-mass component has the zero posterior.

## Reference

* OpenAI, [`GaussianInformation.lean`, lines 145–182]
  (https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L145-L182).
  We use Mathlib's `NormedSpace.normalize` for the radial map and native Markov kernels for
  the transition probabilities. `rowsLaw` gives the independent Gaussian row array;
  `ProbabilityTheory.map_pi_eq_stdGaussian` identifies each row with independent standard
  real Gaussian coordinates.
-/

@[expose] public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathlibExt.Probability.GaussianBlockSphericalPotential

open SubsphereRegression

/-- The ambient real Euclidean space; the model does not require signals on a subtype. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Radial normalization is measurable, including at the zero fallback. -/
theorem measurable_normalize (d : ℕ) :
    Measurable (NormedSpace.normalize : Ambient d → Ambient d) :=
  continuous_norm.measurable.inv.smul measurable_id

/-- Normalize volume on the open unit ball and push it forward by `NormedSpace.normalize`. -/
def sphericalLaw (d : ℕ) : Measure (Ambient d) :=
  let U := Metric.ball (0 : Ambient d) 1
  ((volume U)⁻¹ • volume.restrict U).map NormedSpace.normalize

/-- The ambient radial law has mass one in every dimension, including dimension zero. -/
instance isProbabilityMeasure_sphericalLaw (d : ℕ) : IsProbabilityMeasure (sphericalLaw d) := by
  refine ⟨?_⟩
  let U := Metric.ball (0 : Ambient d) 1
  change (((volume U)⁻¹ • volume.restrict U).map NormedSpace.normalize) Set.univ = 1
  rw [Measure.map_apply (measurable_normalize d) MeasurableSet.univ, Set.preimage_univ,
    smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_ne_top

/-- The lower integral of the inverse-distance kernel with exponent `2 * (d / 16)`. -/
def kernelIntegral {d : ℕ} (ν : Measure (Ambient d)) (s : Ambient d) : ℝ≥0∞ :=
  ∫⁻ u, ((ENNReal.ofReal ‖u - s‖)⁻¹) ^ (2 * (d / 16)) ∂ν

/-- In dimensions below sixteen, the kernel integral is the total mass, even at the diagonal. -/
theorem kernelIntegral_of_lt_sixteen {d : ℕ} (ν : Measure (Ambient d))
    (s : Ambient d) (hd : d < 16) : kernelIntegral ν s = ν Set.univ := by
  simp [kernelIntegral, Nat.div_eq_of_lt hd]

/-- The Bochner log interaction; infinite kernel values project to zero before the logarithm. -/
def logInteraction {d : ℕ} (ν : Measure (Ambient d)) : ℝ :=
  ∫ s, Real.log (kernelIntegral ν s).toReal ∂ν

/-- Real relative entropy against the radial law minus the real log interaction. -/
def potential {d : ℕ} (ν : Measure (Ambient d)) : ℝ :=
  (klDiv ν (sphericalLaw d)).toReal - logInteraction ν

/-- Domination by a positive real multiple of the ambient radial law. -/
def HasBoundedDensity {d : ℕ} (ν : Measure (Ambient d)) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ν ≤ ENNReal.ofReal H • sphericalLaw d

/-- The observation consists of the `d / 16` rows and their exact labels. -/
abbrev Observation (d : ℕ) := Rows (d / 16) d × (Fin (d / 16) → ℝ)

/-- A block transition sees the previous state and the entire row–label observation. -/
abbrev BlockRule (d N : ℕ) :=
  {κ : Kernel (Fin N × Observation d) (Fin N) // IsMarkovKernel κ}

instance {d N : ℕ} (κ : BlockRule d N) : IsMarkovKernel κ.val := κ.property

/-- An incoming signal–state pair together with an array of fresh rows. -/
abbrev BlockSample (d N : ℕ) := (Ambient d × Fin N) × Rows (d / 16) d

/-- Give the rule the previous state, the new rows, and their labels against the same signal. -/
def ruleInput {d N : ℕ} (x : BlockSample d N) : Fin N × Observation d :=
  (x.1.2, x.2, rowLabels x.2 x.1.1)

/-- The row–label observation and the old state are jointly measurable. -/
theorem measurable_ruleInput (d N : ℕ) : Measurable (ruleInput (d := d) (N := N)) := by
  have hrows : Measurable (fun x : BlockSample d N ↦ x.2) := measurable_snd
  have hsignal : Measurable (fun x : BlockSample d N ↦ x.1.1) := measurable_fst.fst
  exact measurable_fst.snd.prodMk
    (hrows.prodMk (measurable_rowLabels.comp (hrows.prodMk hsignal)))

/-- The measurable weight for one outgoing state is the corresponding Markov kernel atom. -/
def transitionWeight {d N : ℕ} (κ : BlockRule d N) (w : Fin N)
    (x : BlockSample d N) : ℝ≥0∞ := κ.val (ruleInput x) {w}

/-- For a fixed destination the transition weight is measurable in the full block sample. -/
theorem measurable_transitionWeight {d N : ℕ} (κ : BlockRule d N) (w : Fin N) :
    Measurable (transitionWeight κ w) :=
  (Kernel.measurable_coe κ.val (measurableSet_singleton w)).comp (measurable_ruleInput d N)

/-- The outgoing weights sum to one: they are the atoms of a probability measure on the
finite destination type. -/
theorem sum_transitionWeight {d N : ℕ} (κ : BlockRule d N) (x : BlockSample d N) :
    ∑ w : Fin N, transitionWeight κ w x = 1 := by
  change (∑ w : Fin N, κ.val (ruleInput x) {w}) = 1
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- Adjoin a fresh Gaussian block and sum the weighted pushforwards for all destinations.
The first coordinate of each pushforward is the unchanged signal. -/
def outgoingLaw {d N : ℕ} (μ : Measure (Ambient d × Fin N))
    (κ : BlockRule d N) : Measure (Ambient d × Fin N) :=
  let fresh := μ.prod (FixedStream.rowsLaw (Ambient d) (d / 16))
  ∑ w : Fin N, (fresh.withDensity (transitionWeight κ w)).map (fun x ↦ (x.1.1, w))

/-- The block observation and transition do not change the signal marginal. -/
theorem outgoingLaw_map_fst {d N : ℕ} (μ : Measure (Ambient d × Fin N)) (κ : BlockRule d N) :
    (outgoingLaw μ κ).map Prod.fst = μ.map Prod.fst := by
  let fresh := μ.prod (FixedStream.rowsLaw (Ambient d) (d / 16))
  ext U hU
  let E : Set (BlockSample d N) := (fun x : BlockSample d N ↦ x.1.1) ⁻¹' U
  have hE : MeasurableSet E := measurable_fst.fst hU
  rw [Measure.map_apply measurable_fst hU]
  change ((∑ w : Fin N, (fresh.withDensity (transitionWeight κ w)).map
    (fun x ↦ (x.1.1, w))) (Prod.fst ⁻¹' U)) = μ.map Prod.fst U
  rw [sum_apply]
  have hterm (w : Fin N) : ((fresh.withDensity (transitionWeight κ w)).map
      (fun x ↦ (x.1.1, w))) (Prod.fst ⁻¹' U) = ∫⁻ x in E, transitionWeight κ w x ∂fresh := by
    rw [Measure.map_apply (measurable_fst.fst.prodMk measurable_const) (measurable_fst hU)]
    exact withDensity_apply (transitionWeight κ w) hE
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ (fun w _ ↦ measurable_transitionWeight κ w)]
  simp_rw [sum_transitionWeight, setLIntegral_one]
  change fresh ((Prod.fst ∘ Prod.fst) ⁻¹' U) = μ.map Prod.fst U
  rw [← Measure.map_apply (measurable_fst.comp measurable_fst) hU,
    ← Measure.map_map measurable_fst measurable_fst]
  simp [fresh]

/-- The signal component of a joint law at state `w`, retaining its unnormalized mass. -/
def stateComponent {d N : ℕ} (μ : Measure (Ambient d × Fin N)) (w : Fin N) :
    Measure (Ambient d) :=
  (μ.restrict {x | x.2 = w}).map Prod.fst

/-- A component measures exactly the joint event in the specified state. -/
theorem stateComponent_apply {d N : ℕ} (μ : Measure (Ambient d × Fin N)) (w : Fin N)
    {U : Set (Ambient d)} (hU : MeasurableSet U) :
    stateComponent μ w U = μ (U ×ˢ {w}) := by
  rw [stateComponent, Measure.map_apply measurable_fst hU,
    Measure.restrict_apply (measurable_fst hU)]
  rfl

/-- Normalize the state component by its own mass in the native extended-real convention. -/
def posterior {d N : ℕ} (μ : Measure (Ambient d × Fin N)) (w : Fin N) : Measure (Ambient d) :=
  (stateComponent μ w Set.univ)⁻¹ • stateComponent μ w

/-- A state of zero joint mass has the zero posterior. -/
theorem posterior_eq_zero_of_stateComponent_univ_eq_zero {d N : ℕ}
    {μ : Measure (Ambient d × Fin N)} {w : Fin N}
    (h : stateComponent μ w Set.univ = 0) : posterior μ w = 0 := by
  have hzero : stateComponent μ w = 0 := Measure.measure_univ_eq_zero.mp h
  rw [posterior, hzero, smul_zero]

/-- A component of positive finite mass gives a probability posterior. -/
theorem isProbabilityMeasure_posterior {d N : ℕ} (μ : Measure (Ambient d × Fin N)) (w : Fin N)
    (hnz : stateComponent μ w Set.univ ≠ 0) (hfin : stateComponent μ w Set.univ ≠ ∞) :
    IsProbabilityMeasure (posterior μ w) := by
  refine ⟨?_⟩
  rw [posterior, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hnz hfin]

/-- Average the posterior potentials with the component masses of the same joint law.
A zero-mass state has zero weight, and infinite masses project to zero. -/
def averagePotential {d N : ℕ} (μ : Measure (Ambient d × Fin N)) : ℝ :=
  ∑ w : Fin N, (stateComponent μ w Set.univ).toReal * potential (posterior μ w)

end MathlibExt.Probability.GaussianBlockSphericalPotential
