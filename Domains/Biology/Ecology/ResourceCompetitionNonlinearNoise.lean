/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Two species competing for one resource under nonlinear environmental noise

Two species with densities `x₁, x₂ ≥ 0` share one resource `R(x) = R̄ - a₁ x₁ - a₂ x₂`. Species `i`
has death rate `αᵢ`, conversion rate `bᵢ` and an environmental noise whose amplitude is
`gᵢ(x) = √(βᵢ xᵢ)`, so that the densities solve the Itô system
`dxᵢ = xᵢ (-αᵢ + bᵢ R(x)) dt + xᵢ √(βᵢ xᵢ) dBᵢ` with independent standard Brownian motions
`B₁, B₂` (Hening and Nguyen, Theorem 4.2, Eq. (4.5)). In the notation
`dxᵢ = xᵢ fᵢ(x) dt + xᵢ gᵢ(x) dEᵢ` of their Eq. (4.1), `E = ΓᵀB` with `ΓᵀΓ = Σ`, here `Σ` is the
identity matrix, `fᵢ = -αᵢ + bᵢ R` and `gᵢ(x) = √(βᵢ xᵢ)`.

This file states the model and the notions the coexistence theorem uses.

## Main definitions

* `Params`: the constants `R̄, aᵢ, bᵢ, αᵢ, βᵢ` with their sign conditions.
* `Params.resource`, `Params.f`, `Params.g`: the resource and the coefficients of the system.
* `Params.generator`: the generator of the system on `C²` test functions.
* `Params.IsDiffusion P`: the kernel `P` of path laws is the continuous Markov diffusion solving
  the system, specified by its martingale problem.
* `IsInvariant`, `IsErgodic`: invariant and ergodic probability measures of the transition
  kernels.
* `Params.invasionRate μ i`: the invasion rate `Λᵢ(μ) = ∫ (fᵢ - σᵢᵢ gᵢ²/2) dμ`, with `σᵢᵢ = 1`.
* `IsPersistentInProbability P j`, `Coexist P`: Definition 3.2 of the preprint arXiv:1810.00954v2.
* `Params.crossInvasionRate`: the closed form of the invasion rate of the invader on the
  invariant measure of the other species, the quantities `Λ_{x₂}` and `Λ_{x₁}` of the theorem.

## Main results

* `Params.f_origin`, `Params.g_origin`, `Params.invasionRate_originMeasure`: at the origin the
  noise vanishes and the invasion rate of species `i` is `bᵢ R̄ - αᵢ`.
* `Params.invasionRate_one_of_ae`, `Params.invasionRate_zero_of_ae`: on a probability measure
  carried by one axis, the invasion rate of the absent species is
  `(b R̄ - α) - b a ∫ x dμ`, the integral displayed in the source.

## Implementation notes

The process is a kernel `P` from initial states to path laws on `C(ℝ≥0, ℝ≥0²)`. The system is
specified, as for the other Kolmogorov systems of this library, by the martingale problem of its
generator on compactly supported `C²` test functions together with the Markov property, the
preservation of the coordinate faces, and the Feller property of its transition kernels
(`Params.IsDiffusion`). The source states none of the last three for this system; they are part of
the specification, and no such kernel is constructed.

## References

* A. Hening and D. H. Nguyen, *The competitive exclusion principle in stochastic environments*,
  J. Math. Biol. 80 (2020), 1323–1351, doi:10.1007/s00285-019-01464-y. The locators are those of
  the preprint arXiv:1810.00954v2, not of the published numbering: Definition 3.2, Eqs. (4.1)–(4.2)
  and Theorem 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise

/-- The densities of the two species. -/
abbrev State := Fin 2 → ℝ≥0

/-- The ambient real vector space of densities. -/
abbrev Ambient := Fin 2 → ℝ

/-- Continuous trajectories on nonnegative time. -/
abbrev Trajectory := C(ℝ≥0, State)

/-- Real coordinates of a state. -/
def coordinates (x : State) : Ambient := fun i => x i

/-- The state with no individual of either species, the origin of the orthant. -/
def origin : State := 0

/-- States in which both species are present. -/
def interiorStates : Set State := {x | ∀ i, 0 < x i}

/-- The boundary `∂ℝ²₊ = [0, ∞)² \ (0, ∞)²` of the orthant: some species is absent. -/
def boundary : Set State := {x | x 0 = 0 ∨ x 1 = 0}

/-- The relative interior of the axis of species `i`: species `i` present, the other absent. -/
def speciesAxis (i : Fin 2) : Set State := {x | 0 < x i ∧ ∀ j, j ≠ i → x j = 0}

/-- **The constants of the model.** The carrying resource `R̄ > 0`, the resource use `aᵢ > 0`, the
conversion rates `bᵢ > 0`, the death rates `αᵢ ≥ 0` and the noise intensities `βᵢ > 0` of the two
species. -/
structure Params where
  /-- The resource level `R̄` of an empty habitat. -/
  Rbar : ℝ
  /-- The resource use `aᵢ` of an individual of species `i`. -/
  a : Fin 2 → ℝ
  /-- The conversion rate `bᵢ` of resource into growth of species `i`. -/
  b : Fin 2 → ℝ
  /-- The death rate `αᵢ` of species `i`. -/
  α : Fin 2 → ℝ
  /-- The intensity `βᵢ` of the environmental noise of species `i`. -/
  β : Fin 2 → ℝ
  Rbar_pos : 0 < Rbar
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  α_nonneg : ∀ i, 0 ≤ α i
  β_pos : ∀ i, 0 < β i

namespace Params

variable (p : Params)

/-- **The resource** `R(x) = R̄ - a₁ x₁ - a₂ x₂`, depending linearly on the densities. -/
def resource (x : State) : ℝ := p.Rbar - ∑ i, p.a i * (x i : ℝ)

/-- The per-capita growth drift `fᵢ(x) = -αᵢ + bᵢ R(x)` of species `i`. -/
def f (i : Fin 2) (x : State) : ℝ := -p.α i + p.b i * p.resource x

/-- The noise amplitude `gᵢ(x) = √(βᵢ xᵢ)` of species `i`, so that the noise term of `xᵢ` is
`xᵢ √(βᵢ xᵢ) dBᵢ`. -/
noncomputable def g (i : Fin 2) (x : State) : ℝ := Real.sqrt (p.β i * (x i : ℝ))

/-- **The generator** of `dxᵢ = xᵢ fᵢ(x) dt + xᵢ gᵢ(x) dBᵢ`, with independent Brownian motions,
on a `C²` test function `φ` of the ambient plane:
`(Lφ)(x) = ∑ᵢ xᵢ fᵢ(x) ∂ᵢφ(x) + (1/2) ∑ᵢ xᵢ² gᵢ(x)² ∂ᵢᵢφ(x)`. -/
noncomputable def generator (φ : Ambient → ℝ) (x : State) : ℝ :=
  (∑ i, (x i : ℝ) * p.f i x * fderiv ℝ φ (coordinates x) (Pi.single i 1)) +
    (1 / 2 : ℝ) * ∑ i, (x i : ℝ) ^ 2 * p.g i x ^ 2 *
      fderiv ℝ (fun z => fderiv ℝ φ z (Pi.single i 1)) (coordinates x) (Pi.single i 1)

end Params

/-- The canonical filtration generated by the trajectory up to each time. -/
noncomputable def trajectoryFiltration : Filtration ℝ≥0 (borel Trajectory) :=
  Filtration.natural (fun t (ω : Trajectory) => ω t)
    (fun t => (continuous_eval_const t).measurable.stronglyMeasurable)

/-- Transition laws of a kernel of trajectory laws. -/
noncomputable def transition (P : Kernel State Trajectory) (t : ℝ≥0) : Kernel State State :=
  P.map (fun ω => ω t)

/-- **The continuous Markov diffusion solving the system.** This is a model specification, not a
result of the source: the source gives the system as the Itô SDE, and this structure describes its
Markov solution `P`, the path laws of the process started from each state `x`, by the following
properties of `P`.

* `martingale`: for every compactly supported `C²` test function `φ`, the process
  `φ(x(t)) - φ(x(0)) - ∫₀ᵗ (Lφ)(x(s)) ds` is a martingale for the natural filtration, where `L` is
  `Params.generator`: the weak-solution form of the SDE;
* `initial`, `probability`: the paths start at `x` and each `P x` is a probability measure;
* `markov`: the Markov property with the transition kernels `transition P t`;
* `faces`: a species is absent at a time exactly when it is absent at time `0`;
* `feller`: the transition kernels act continuously on bounded continuous functions.

No such kernel is constructed here, and the declaration does not assert that one exists. -/
structure Params.IsDiffusion (p : Params) (P : Kernel State Trajectory) : Prop where
  probability : IsMarkovKernel P
  initial : ∀ x, ∀ᵐ ω ∂P x, ω 0 = x
  martingale : ∀ x φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    Martingale (fun (t : ℝ≥0) (ω : Trajectory) => φ (coordinates (ω t)) - φ (coordinates (ω 0)) -
      ∫ s in (0 : ℝ)..(t : ℝ), p.generator φ (ω s.toNNReal)) trajectoryFiltration (P x)
  markov : ∀ x s t (φ : BoundedContinuousFunction State ℝ),
    (P x)[fun ω => φ (ω (s + t)) | trajectoryFiltration s] =ᵐ[P x]
      fun ω => ∫ z, φ z ∂transition P t (ω s)
  faces : ∀ x, ∀ᵐ ω ∂P x, ∀ t i, (ω t i = 0 ↔ x i = 0)
  feller : ∀ t (φ : BoundedContinuousFunction State ℝ),
    Continuous (fun x => ∫ z, φ z ∂transition P t x)

/-- The point mass at the origin, the invariant measure of the empty habitat. -/
noncomputable def originMeasure : ProbabilityMeasure State :=
  ⟨Measure.dirac origin, inferInstance⟩

/-- **Invariance** of a probability measure under every transition kernel. -/
def IsInvariant (P : Kernel State Trajectory) (μ : ProbabilityMeasure State) : Prop :=
  ∀ t, (transition P t).Invariant (μ : Measure State)

/-- **Ergodicity** of an invariant probability measure, as extremality among invariant probability
measures: `μ` is invariant and whenever it is a proper convex combination of two invariant
probability measures, both equal `μ`. -/
def IsErgodic (P : Kernel State Trajectory) (μ : ProbabilityMeasure State) : Prop :=
  IsInvariant P μ ∧ ∀ (ν η : ProbabilityMeasure State) (a : ℝ),
    IsInvariant P ν → IsInvariant P η → 0 < a → a < 1 →
    (μ : Measure State) = ENNReal.ofReal a • (ν : Measure State) +
      ENNReal.ofReal (1 - a) • (η : Measure State) → ν = μ ∧ η = μ

/-- **Species `j` survives on its own**: started with only species `j` present, it is persistent in
probability, that is, for every `ε > 0` there is `δ > 0` such that
`liminf_{t → ∞} P_y {x_j(t) > δ} ≥ 1 - ε` for every initial state `y` on the axis of `j`. -/
def SurvivesAlone (P : Kernel State Trajectory) (j : Fin 2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ speciesAxis j,
    ENNReal.ofReal (1 - ε) ≤ liminf (fun t : ℝ≥0 => P y {ω | δ < (ω t j : ℝ)}) atTop

/-- **Persistence in probability** of species `j` (Definition 3.2 of the preprint
arXiv:1810.00954v2): for every `ε > 0` there is `δ > 0` such that, for every initial state `y` with
both species present, `liminf_{t → ∞} P_y {x_j(t) > δ} ≥ 1 - ε`. -/
def IsPersistentInProbability (P : Kernel State Trajectory) (j : Fin 2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ interiorStates,
    ENNReal.ofReal (1 - ε) ≤ liminf (fun t : ℝ≥0 => P y {ω | δ < (ω t j : ℝ)}) atTop

/-- **Coexistence** (Definition 3.2 of the preprint arXiv:1810.00954v2): both species are persistent
in probability. -/
def Coexist (P : Kernel State Trajectory) : Prop :=
  ∀ j, IsPersistentInProbability P j

namespace Params

variable (p : Params)

/-- The corrected growth `fᵢ(x) - σᵢᵢ gᵢ(x)²/2` whose average is the invasion rate, with
`σᵢᵢ = 1` for independent standard Brownian motions. -/
noncomputable def correctedGrowth (i : Fin 2) (x : State) : ℝ := p.f i x - p.g i x ^ 2 / 2

/-- **The invasion rate** `Λᵢ(μ) = ∫ (fᵢ - σᵢᵢ gᵢ²/2) dμ` of species `i` into the community whose
invariant probability measure is `μ` (Eq. (4.2) of the source, preprint numbering). It is a Bochner
integral, so it is `0` when `fᵢ - gᵢ²/2` is not `μ`-integrable. -/
noncomputable def invasionRate (μ : ProbabilityMeasure State) (i : Fin 2) : ℝ :=
  ∫ x, p.correctedGrowth i x ∂(μ : Measure State)

/-- **The invasion rate of species `j` on the invariant measure of species `i` alone**, in closed
form: `(b_j R̄ - α_j) - b_j a_i (b_i R̄ - α_i) / (b_i a_i + β_i / 2)`. For `i = 1`, `j = 2` this is
`Λ_{x₂}` and for `i = 2`, `j = 1` it is `Λ_{x₁}` of the source's Theorem 4.2. -/
noncomputable def crossInvasionRate (j i : Fin 2) : ℝ :=
  (p.b j * p.Rbar - p.α j) -
    p.b j * p.a i * (p.b i * p.Rbar - p.α i) / (p.b i * p.a i + p.β i / 2)


@[simp] theorem resource_origin : p.resource origin = p.Rbar := by
  simp [resource, origin]

/-- At the origin the growth drift of species `i` is `bᵢ R̄ - αᵢ`. -/
theorem f_origin (i : Fin 2) : p.f i origin = p.b i * p.Rbar - p.α i := by
  simp [f]
  ring

/-- The noise amplitude vanishes at the origin. -/
@[simp] theorem g_origin (i : Fin 2) : p.g i origin = 0 := by
  simp [g, origin]

theorem correctedGrowth_origin (i : Fin 2) :
    p.correctedGrowth i origin = p.b i * p.Rbar - p.α i := by
  simp [correctedGrowth, f_origin]

/-- **At the origin the invasion rate** of species `i` is `bᵢ R̄ - αᵢ`: the noise vanishes there. -/
theorem invasionRate_originMeasure (i : Fin 2) :
    p.invasionRate originMeasure i = p.b i * p.Rbar - p.α i := by
  change ∫ x, p.correctedGrowth i x ∂(Measure.dirac origin) = _
  rw [integral_dirac, correctedGrowth_origin]

/-- **Invasion rate on the axis of species `0`.** If the probability measure `μ` is carried by the
states without species `1`, and the density of species `0` is `μ`-integrable, the invasion rate of
species `1` is `(b₁ R̄ - α₁) - b₁ a₀ ∫ x₀ dμ`. -/
theorem invasionRate_one_of_ae (μ : ProbabilityMeasure State)
    (h1 : ∀ᵐ x ∂(μ : Measure State), x 1 = 0)
    (hint : Integrable (fun x : State => (x 0 : ℝ)) (μ : Measure State)) :
    p.invasionRate μ 1 = (p.b 1 * p.Rbar - p.α 1) -
      p.b 1 * p.a 0 * ∫ x, (x 0 : ℝ) ∂(μ : Measure State) := by
  have hae : ∀ᵐ x ∂(μ : Measure State), p.correctedGrowth 1 x =
      (p.b 1 * p.Rbar - p.α 1) - p.b 1 * p.a 0 * (x 0 : ℝ) := by
    filter_upwards [h1] with x hx
    simp [correctedGrowth, f, g, resource, Fin.sum_univ_two, hx]
    ring
  rw [invasionRate, integral_congr_ae hae,
    integral_sub (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul]
  simp

/-- **Invasion rate on the axis of species `1`.** The symmetric statement: if `μ` is carried by
the states without species `0` and `x₁` is `μ`-integrable, the invasion rate of species `0` is
`(b₀ R̄ - α₀) - b₀ a₁ ∫ x₁ dμ`. -/
theorem invasionRate_zero_of_ae (μ : ProbabilityMeasure State)
    (h0 : ∀ᵐ x ∂(μ : Measure State), x 0 = 0)
    (hint : Integrable (fun x : State => (x 1 : ℝ)) (μ : Measure State)) :
    p.invasionRate μ 0 = (p.b 0 * p.Rbar - p.α 0) -
      p.b 0 * p.a 1 * ∫ x, (x 1 : ℝ) ∂(μ : Measure State) := by
  have hae : ∀ᵐ x ∂(μ : Measure State), p.correctedGrowth 0 x =
      (p.b 0 * p.Rbar - p.α 0) - p.b 0 * p.a 1 * (x 1 : ℝ) := by
    filter_upwards [h0] with x hx
    simp [correctedGrowth, f, g, resource, Fin.sum_univ_two, hx]
    ring
  rw [invasionRate, integral_congr_ae hae,
    integral_sub (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul]
  simp

end Params

end Domains.Biology.Ecology.ResourceCompetitionNonlinearNoise
