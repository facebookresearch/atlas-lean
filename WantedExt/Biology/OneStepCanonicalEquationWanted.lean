/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

namespace WantedExt.Biology.OneStepCanonicalEquationWanted

open MeasureTheory Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted

/-- Monomorphic logistic equilibrium density. -/
noncomputable def equilibrium (b d : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (b x - d x) / c x x

/-- Mutant-first invasion fitness; `fitnessGradient` uses the opposite argument order. -/
noncomputable def invasionFitness (b d : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (y x : ℝ) : ℝ :=
  b y - d y - c y x * equilibrium b d c x

/-- A finite measure concentrated at one trait, with nonnegative mass. -/
noncomputable def monomorphic (z x : ℝ) : FiniteMeasure ℝ :=
  Real.toNNReal z • ⟨Measure.dirac x, inferInstance⟩

/-- The population measure `K⁻¹ ∑ᵢ δ_{xᵢ}`; the list retains multiplicities. -/
noncomputable def empirical (K : ℕ) (xs : List ℝ) : FiniteMeasure ℝ :=
  (xs.map (fun x => monomorphic (K : ℝ)⁻¹ x)).sum

/-- Remove one individual. On empirical states and occupied traits this removes mass `1/K`. -/
noncomputable def removeIndividual (K : ℕ) (μ : FiniteMeasure ℝ) (x : ℝ) :
    FiniteMeasure ℝ :=
  ⟨μ.toMeasure - (monomorphic (K : ℝ)⁻¹ x).toMeasure, inferInstance⟩

/-- Generator (2.4): clone births, mutant births, and logistic deaths, respectively.
The finite sum integrates against `M(x,dh) = ∑_{h=-A}^A p(x,h) δ_h`. -/
noncomputable def logisticGenerator (K : ℕ) (u σ : ℝ) (b d m : ℝ → ℝ)
    (c : ℝ → ℝ → ℝ) (p : ℝ → ℤ → ℝ) (A : ℕ)
    (F : FiniteMeasure ℝ →ᵇ ℝ) (μ : FiniteMeasure ℝ) : ℝ :=
  (K : ℝ) * ∫ x,
    (1 - u * m x) * b x * (F (μ + monomorphic (K : ℝ)⁻¹ x) - F μ) +
    u * m x * b x *
      (∑ h ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
        p x h * (F (μ + monomorphic (K : ℝ)⁻¹ (x + σ * h)) - F μ)) +
    (d x + ∫ y, c x y ∂μ.toMeasure) * (F (removeIndividual K μ x) - F μ)
    ∂μ.toMeasure

/-- The localized martingale problem for the logistic generator. Localization avoids
requiring a second initial population moment. Paths are càdlàg empirical measures supported
in the trait interval. Stopping times tend to infinity, excluding a finite explosion time. -/
noncomputable def IsIndividualBasedModel (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (ν : ℝ≥0 → Ω → FiniteMeasure ℝ) (K : ℕ) (u σ lo hi : ℝ)
    (b d m : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (p : ℝ → ℤ → ℝ) (A : ℕ) : Prop :=
  Adapted ℱ ν ∧
  (∀ᵐ ω ∂P, IsCadlag (fun t => ν t ω) ∧
    ∀ t, ∃ xs : List ℝ, (∀ x ∈ xs, x ∈ Set.Icc lo hi) ∧ ν t ω = empirical K xs) ∧
  (∀ (F : FiniteMeasure ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ => logisticGenerator K u σ b d m c p A F
      (ν ⟨max s 0, le_max_right s 0⟩ ω)) volume 0 t) ∧
  ∃ τ : ℕ → Ω → ℝ≥0,
    (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop atTop) ∧
    ∀ (F : FiniteMeasure ℝ →ᵇ ℝ) (n : ℕ),
      Martingale (fun t ω =>
        F (ν (min t (τ n ω)) ω) - F (ν 0 ω) -
          ∫ s in (0 : ℝ)..(min t (τ n ω) : ℝ),
            logisticGenerator K u σ b d m c p A F
              (ν ⟨max s 0, le_max_right s 0⟩ ω)) ℱ P

/-- Canonical equation (4.3), written as the integral against the finite integer mutation law. -/
noncomputable def canonicalDrift (b d m : ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (p : ℝ → ℤ → ℝ) (A : ℕ) (x : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
    (h : ℝ) * max ((h : ℝ) * m x * equilibrium b d c x *
      fitnessGradient (fun resident mutant => invasionFitness b d c mutant resident) x) 0 * p x h

/-- Skorokhod `J₁` distance on `[0,T]`, using Lévy–Prokhorov distance for finite measures.
Increasing order isomorphisms of the compact time interval are its increasing homeomorphisms.
For measures supported in the trait interval, inclusion into `ℝ` preserves the weak topology. -/
noncomputable def skorokhodDistance (T : ℝ≥0) (η ζ : ℝ≥0 → FiniteMeasure ℝ) : ℝ :=
  ⨅ e : Set.Icc (0 : ℝ≥0) T ≃o Set.Icc (0 : ℝ≥0) T,
    max (⨆ t : Set.Icc (0 : ℝ≥0) T, |((e t).val : ℝ) - (t.val : ℝ)|)
      (⨆ t : Set.Icc (0 : ℝ≥0) T,
        levyProkhorovDist (η t.val).toMeasure (ζ (e t).val).toMeasure)

/-- **One-step convergence to the canonical equation of adaptive dynamics.**
An asexual logistic individual-based population on the compact interval `[lo,hi]`, with
nonzero mutant fitness gradient, converges simultaneously in the large-population, rare-mutation
and small-step regime to `equilibrium b d c (x t) δ_{x t}`. For every positive time horizon the
whole rescaled path converges in probability in the Skorokhod `J₁` topology, and `x` solves the
canonical equation with initial trait `x₀`.

The hypotheses spell out Assumption 1: nonnegative bounded birth, death and competition rates,
positive net growth, a uniform positive lower bound on self-competition, `C²` extensions near
the trait interval, mutation probabilities in `[0,1]`, and uniformly bounded integer mutation
support with `x+h` in the interval. For every supported integer mutation step, the mutation
weight is Lipschitz on the trait interval, hence continuous and measurable there, matching
the source's mutation-kernel regularity. The unspecified "small α" is an existential positive
threshold, rather than a chosen numerical bound.
Convergence in law of the initial density to its constant limit is expressed by bounded
continuous test functions; the initial `Lᵖ` bound uses nonnegative extended integrals. Event
probabilities use the outer-measure convention, including events involving entire paths.

Source: M. Baar, A. Bovier and N. Champagnat, "From stochastic, individual-based models to the
canonical equation of adaptive dynamics – in one step", arXiv:1505.02421, Assumptions 1 and 3,
equations (2.4), (4.1)–(4.3), Theorem 4.1, and Proposition 9.1;
https://doi.org/10.48550/arXiv.1505.02421. Published in Annals of Applied Probability 27(2)
(2017), 1093–1170, https://doi.org/10.1214/16-aap1227. -/
public theorem_wanted oneStepConvergence
    (lo hi : ℝ) (hinterval : lo ≤ hi)
    (b d m : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (p : ℝ → ℤ → ℝ) (A : ℕ)
    (hbounded : ∃ B D C : ℝ, ∀ x ∈ Set.Icc lo hi,
      0 ≤ b x ∧ b x ≤ B ∧ 0 ≤ d x ∧ d x ≤ D ∧
      ∀ y ∈ Set.Icc lo hi, 0 ≤ c x y ∧ c x y ≤ C)
    (hgrowth : ∀ x ∈ Set.Icc lo hi, d x < b x)
    (hcompetition : ∃ c₀ > 0, ∀ x ∈ Set.Icc lo hi, c₀ ≤ c x x)
    (hregular : ∀ x ∈ Set.Icc lo hi,
      ContDiffAt ℝ 2 b x ∧ ContDiffAt ℝ 2 d x ∧ ContDiffAt ℝ 2 m x ∧
      ∀ y ∈ Set.Icc lo hi, ContDiffAt ℝ 2 (fun q : ℝ × ℝ => c q.1 q.2) (x, y))
    (hmutation : ∀ x ∈ Set.Icc lo hi, m x ∈ Set.Icc 0 1 ∧
      (∑ h ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), p x h) = 1 ∧
      ∀ h ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
        0 ≤ p x h ∧ (0 < p x h → x + h ∈ Set.Icc lo hi))
    (hkernel : ∀ h ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
      ∃ L : ℝ≥0, LipschitzOnWith L (fun x : ℝ => p x h) (Set.Icc lo hi))
    (hgradient : ∀ x ∈ Set.Icc lo hi,
      fitnessGradient (fun resident mutant => invasionFitness b d c mutant resident) x ≠ 0)
    (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc lo hi)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N₀ : ℕ → Ω → ℕ) (hN₀ : ∀ K, Measurable (N₀ K))
    (hinitialLaw : ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun K => ∫ ω, F ((N₀ K ω : ℝ) / K) ∂P)
        atTop (𝓝 (F (equilibrium b d c x₀))))
    (hinitialLp : ∃ r : ℝ, 1 < r ∧ ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
      (∫⁻ ω, ENNReal.ofReal (|(N₀ K ω : ℝ) / K| ^ r) ∂P) ≤ ENNReal.ofReal C) :
    ∃ α₀ > 0, ∀ (α : ℝ) (hα : 0 < α) (hαSmall : α < α₀)
      (u σ : ℕ → ℝ)
      (hscalingRange : ∀ K : ℕ, 1 ≤ K →
        u K ∈ Set.Icc 0 1 ∧ σ K ∈ Set.Icc 0 1)
      (hsigmaLower : Asymptotics.IsLittleO atTop
        (fun K : ℕ => (K : ℝ) ^ (-1 / 2 + α)) σ)
      (hsigmaSmall : Asymptotics.IsLittleO atTop σ (fun _ : ℕ => (1 : ℝ)))
      (huLower : Asymptotics.IsLittleO atTop
        (fun K : ℕ => Real.exp (-((K : ℝ) ^ α))) u)
      (huUpper : Asymptotics.IsLittleO atTop u
        (fun K : ℕ => σ K ^ (1 + α) / ((K : ℝ) * Real.log K)))
      (ν : ℕ → ℝ≥0 → Ω → FiniteMeasure ℝ)
      (ℱ : ℕ → Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (hmodel : ∀ K : ℕ, 1 ≤ K →
        IsIndividualBasedModel Ω P (ℱ K) (ν K) K (u K) (σ K) lo hi b d m c p A)
      (hmonomorphic : ∀ K : ℕ, 1 ≤ K → ∀ᵐ ω ∂P,
        ν K 0 ω = monomorphic ((N₀ K ω : ℝ) / K) x₀),
        ∃ x : ℝ≥0 → ℝ, x 0 = x₀ ∧ Continuous x ∧
          (∀ t, x t ∈ Set.Icc lo hi) ∧
          (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ => x ⟨max s 0, le_max_right s 0⟩)
            (canonicalDrift b d m c p A (x t)) (Set.Ici 0) t) ∧
          ∀ T : ℝ≥0, 0 < T → ∀ ε : ℝ, 0 < ε →
            Tendsto (fun K : ℕ => P {ω |
              ε < skorokhodDistance T
                (fun t => ν K (t / Real.toNNReal ((K : ℝ) * u K * σ K ^ 2)) ω)
                (fun t => monomorphic (equilibrium b d c (x t)) (x t))})
              atTop (𝓝 0)

end WantedExt.Biology.OneStepCanonicalEquationWanted
