/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.PoissonRandomField
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Non-equilibrium allele frequency spectrum

The transient Poisson mutation field and its approach to the stationary spectrum.
-/

@[expose] public section

namespace WantedExt.Biology.NonEquilibriumAlleleSpectrumWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators NNReal
open MathlibExt.Biology.PopulationGenetics.Diffusion

/-- A family of absorbed Wright–Fisher diffusions, specified by the martingale
problem for `generator γ`. Time is in diffusion units and `x` is the initial
frequency. Joint measurability permits independent random mutation ages.
The boundary values are absorbing. -/
def IsWrightFisherFamily {Ω : Type*} [mΩ : MeasurableSpace Ω] (γ : ℝ)
    (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1,
    (∀ ω, X x 0 ω = x) ∧
    (∀ t ω, X x t ω ∈ Icc (0 : ℝ) 1) ∧
    (∀ ω, Continuous fun t => X x t ω) ∧
    Measurable (fun z : ℝ≥0 × Ω => X x z.1 z.2) ∧
    StronglyAdapted (ℱ x) (X x) ∧
    (∀ (ω : Ω) (s t : ℝ≥0), s ≤ t →
      (X x s ω = 0 ∨ X x s ω = 1) → X x t ω = X x s ω) ∧
    ∀ g : ℝ → ℝ, ContDiff ℝ 2 g →
      Martingale (fun t ω => g (X x t ω) - g x -
        ∫ s in (0 : ℝ)..(t : ℝ), generator γ g (X x (Real.toNNReal s) ω))
        (ℱ x) (P x : Measure Ω)

/-- Eventual fixation, observed at integer times. For absorbed continuous paths
this is exactly the event that the hitting time of `1` is finite. -/
def fixationEvent {Ω : Type*} (X : ℝ → ℝ≥0 → Ω → ℝ) (x : ℝ) : Set Ω :=
  ⋃ n : ℕ, {ω | X x (n : ℝ≥0) ω = 1}

/-- The unconditioned probability of fixation by time `t`. Absorption makes
`X x t = 1` equivalent to the hitting time of `1` being at most `t`. -/
noncomputable def fixationCDF {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (x : ℝ) (t : ℝ≥0) : ℝ :=
  (P x : Measure Ω).real {ω | X x t ω = 1}

/-- The fixation-time distribution under the path law conditioned on eventual
fixation. Conditioning on a null event is totalized by `cond`. -/
noncomputable def conditionedFixationCDF {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (x : ℝ) (t : ℝ≥0) : ℝ :=
  (cond (P x : Measure Ω) (fixationEvent X x)).real {ω | X x t ω = 1}

/-- The entrance density `πγ` of Kaj–Mugal. Its density interpretation is on
`(0,1)`; real division supplies totalized endpoint values. -/
noncomputable def entranceDensity (γ y : ℝ) : ℝ :=
  if γ = 0 then 2 / y
  else (1 - Real.exp (-2 * γ * (1 - y))) / (γ * y * (1 - y))

/-- Finite mutation frequencies, with zero marks for lost alleles. -/
abbrev MutationSample := Σ k : ℕ, Fin k → ℝ

/-- The finite-population field law at a fixed horizon. The mutation count is
Poisson with mean `N * θ * t`. Conditional on the count, arrivals are uniform
in `[0,t]`, independent of independent diffusion marks started at `1/N`.
Samples retain fixed alleles; lost alleles have zero marks, ignored by tests
vanishing at zero. At time zero the sample is empty;
the population-size interpretation uses `N > 0`. -/
noncomputable def mutationFieldLaw {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (N : ℕ) (t : ℝ≥0) : Measure MutationSample := by
  classical
  exact Measure.sum fun k : ℕ =>
    (poissonMeasure (Real.toNNReal ((N : ℝ) * θ * (t : ℝ))) {k}) •
      Measure.map (fun z : Fin k → unitInterval × Ω =>
        (⟨k, fun i => X (1 / (N : ℝ))
          (Real.toNNReal ((t : ℝ) * (1 - (z i).1))) (z i).2⟩ : MutationSample))
        (Measure.pi fun _ : Fin k => (volume : Measure unitInterval).prod
          (P (1 / (N : ℝ)) : Measure Ω))

/-- The actual expected field pairing under `mutationFieldLaw`. -/
noncomputable def expectedFieldPairing {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (N : ℕ) (t : ℝ≥0) (f : ℝ → ℝ) : ℝ :=
  ∫ l, ∑ i, f (l.2 i) ∂mutationFieldLaw θ P X N t

/-- Borel measurable extensions of bounded test functions on `[0,1]`, vanishing
at `0`, with finite weighted absolute integral. -/
def IsSpectrumTest (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∃ C : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) ∧
    f 0 = 0 ∧ Integrable (fun y => |f y| / y) (volume.restrict (Ioo (0 : ℝ) 1))

/-- The time-dependent interior density, weighted by conditioned fixation time. -/
noncomputable def transientDensity {Ω : Type*} [MeasurableSpace Ω]
    (θ γ : ℝ) (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (y : ℝ) : ℝ :=
  θ * kimuraSlope γ * conditionedFixationCDF P X (1 - y) t * entranceDensity γ y

/-- The conditioned integral representation of the transient field pairing. -/
noncomputable def transientPairing {Ω : Type*} [MeasurableSpace Ω]
    (θ γ : ℝ) (P : ℝ → ProbabilityMeasure Ω) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (f : ℝ → ℝ) : ℝ :=
  θ * kimuraSlope γ * ∫ y in Ioo (0 : ℝ) 1,
    f y * conditionedFixationCDF P X (1 - y) t * entranceDensity γ y

/-- **Non-equilibrium allele frequency spectrum.** A monomorphic population has
independent mutations arriving at rate `Nθ`, each starting at `1/N` and evolving
with real selection coefficient `γ`. For every nonnegative time and bounded
measurable test function vanishing at both endpoints with finite
`∫ |f(y)|/y`, the finite-population expected field pairing converges to both the
conditioned and unconditioned fixation-time integral representations.

The interior density is the stationary density times the conditioned fixation
CDF and increases to stationarity. The stationary intensity is
`prfDensity (2 * θ) γ`, reflecting the mutation-arrival convention; stationary
binomial sampling therefore uses the prerequisite `expectedSFS (2 * θ) γ`.
Signed test pairings converge to stationarity without a monotonicity assertion.
For `f(1) ≠ 0`, subtract `f(1) * kimuraFixation γ` inside the integral and add
`θ * f(1) * kimuraSlope γ * t` to retain fixed mutations.

Measurable extensions express the source's test functions on `[0,1]`;
integrability is asserted for the displayed integrands as well as the field
pairings. Nonnegative `θ` is required for the Poisson mutation rate.

Source: Ingemar Kaj and Carina F. Mugal, "The non-equilibrium allele frequency
spectrum in a Poisson random field framework", Theoretical Population Biology
111 (2016), 51–64, https://doi.org/10.1016/j.tpb.2016.06.003.
Preprint arXiv:1512.04925, Section 2 (Propositions 1 and 2) and Section 3.1
(Theorem 1). The martingale-problem specification uses Ethier and Kurtz,
"Markov Processes: Characterization and Convergence" (1986), Chapters 4 and 10. -/
theorem_wanted non_equilibrium_allele_spectrum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (γ θ : ℝ) (hθ : 0 ≤ θ) (P : ℝ → ProbabilityMeasure Ω)
    (X : ℝ → ℝ≥0 → Ω → ℝ) (ℱ : ℝ → Filtration ℝ≥0 mΩ)
    (hWF : IsWrightFisherFamily γ P X ℱ) :
    (∀ y ∈ Ioo (0 : ℝ) 1,
      θ * kimuraSlope γ * entranceDensity γ y = prfDensity (2 * θ) γ y) ∧
    (∀ (t : ℝ≥0) (f : ℝ → ℝ), IsSpectrumTest f → f 1 = 0 →
      (∀ N : ℕ, Integrable (fun l : MutationSample => ∑ i, f (l.2 i))
        (mutationFieldLaw θ P X N t)) ∧
      Integrable (fun y => f y * conditionedFixationCDF P X (1 - y) t *
        entranceDensity γ y) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Integrable (fun y => f y * (fixationCDF P X (1 - y) t / (1 - y)) * (2 / y))
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun N : ℕ => expectedFieldPairing θ P X N t f) atTop
        (𝓝 (transientPairing θ γ P X t f)) ∧
      transientPairing θ γ P X t f =
        θ * ∫ y in Ioo (0 : ℝ) 1,
          f y * (fixationCDF P X (1 - y) t / (1 - y)) * (2 / y)) ∧
    (∀ y ∈ Ioo (0 : ℝ) 1,
      (∀ t : ℝ≥0, transientDensity θ γ P X t y =
        prfDensity (2 * θ) γ y * conditionedFixationCDF P X (1 - y) t) ∧
      (∀ t : ℝ≥0, 0 ≤ transientDensity θ γ P X t y ∧
        transientDensity θ γ P X t y ≤ prfDensity (2 * θ) γ y) ∧
      Monotone (fun t : ℝ≥0 => transientDensity θ γ P X t y) ∧
      Tendsto (fun t : ℝ≥0 => transientDensity θ γ P X t y) atTop
        (𝓝 (prfDensity (2 * θ) γ y))) ∧
    (∀ f : ℝ → ℝ, IsSpectrumTest f → f 1 = 0 →
      Integrable (fun y => f y * prfDensity (2 * θ) γ y)
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun t : ℝ≥0 => transientPairing θ γ P X t f) atTop
        (𝓝 (∫ y in Ioo (0 : ℝ) 1, f y * prfDensity (2 * θ) γ y))) ∧
    (∀ (t : ℝ≥0) (f : ℝ → ℝ), IsSpectrumTest f → f 1 ≠ 0 →
      (∀ N : ℕ, Integrable (fun l : MutationSample => ∑ i, f (l.2 i))
        (mutationFieldLaw θ P X N t)) ∧
      Integrable (fun y => (f y - f 1 * kimuraFixation γ y) *
        conditionedFixationCDF P X (1 - y) t * entranceDensity γ y)
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun N : ℕ => expectedFieldPairing θ P X N t f) atTop
        (𝓝 (transientPairing θ γ P X t (fun y => f y - f 1 * kimuraFixation γ y) +
          θ * f 1 * kimuraSlope γ * (t : ℝ))))

end WantedExt.Biology.NonEquilibriumAlleleSpectrumWanted
