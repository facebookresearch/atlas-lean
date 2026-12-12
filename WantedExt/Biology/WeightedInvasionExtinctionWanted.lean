/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

namespace WantedExt.Biology.WeightedInvasionExtinctionWanted

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

/-- Nonnegative densities and real auxiliary coordinates. -/
abbrev State (n k : ℕ) := (Fin n → ℝ≥0) × (Fin k → ℝ)

/-- Euclidean length of the density vector. -/
noncomputable def densityNorm {n k : ℕ} (z : State n k) : ℝ :=
  Real.sqrt (∑ i, (z.1 i : ℝ) ^ 2)

/-- Euclidean length of the full state vector. -/
noncomputable def stateNorm {n k : ℕ} (z : State n k) : ℝ :=
  Real.sqrt ((∑ i, (z.1 i : ℝ) ^ 2) + ∑ j, z.2 j ^ 2)

/-- Minimum density; the theorem assumes at least one species. -/
noncomputable def minDensity {n k : ℕ} (z : State n k) : ℝ≥0 :=
  sInf (Set.range z.1)

/-- One step of the ecological dynamics at state `z` and environment `ξ`, with fitnesses `F` and
auxiliary map `G`: species `i` moves from density $z.1\ i$ to $z.1\ i \cdot F\ z\ \xi\ i$, and the
auxiliary coordinates become $G\ z\ \xi$. -/
def update {n k : ℕ} {Ξ : Type*}
    (F : State n k → Ξ → Fin n → ℝ≥0) (G : State n k → Ξ → Fin k → ℝ)
    (z : State n k) (ξ : Ξ) : State n k :=
  (fun i => z.1 i * F z ξ i, G z ξ)

/-- The i.i.d. environmental sequence with common law `ν`. -/
noncomputable def noiseLaw {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) :
    Measure (ℕ → Ξ) :=
  Measure.infinitePi (fun _ : ℕ => ν)

/-- The process started at `z`, driven by an environmental sequence `ξ`, with fitnesses `F` and
auxiliary map `G`: its state is `z` at time $0$, and, for every time `t`, its state at time $t + 1$
is $\mathrm{update}\ F\ G$ applied to its state at time `t` and to $\xi\ t$. -/
def trajectory {n k : ℕ} {Ξ : Type*}
    (F : State n k → Ξ → Fin n → ℝ≥0) (G : State n k → Ξ → Fin k → ℝ)
    (z : State n k) (ξ : ℕ → Ξ) : ℕ → State n k
  | 0 => z
  | t + 1 => update F G (trajectory F G z ξ t) (ξ t)

/-- The law of the process from a deterministic initial state. -/
noncomputable def pathLaw {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (z : State n k) :
    Measure (ℕ → State n k) :=
  Measure.map (trajectory F G z) (noiseLaw ν)

/-- Invariance for the one-step law, and ergodicity of the stationary path shift.
The initial state and future environment are independent. -/
def IsErgodicInvariant {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (μ : Measure (State n k)) : Prop :=
  IsProbabilityMeasure μ ∧
    Measure.map (fun q : State n k × Ξ => update F G q.1 q.2) (μ.prod ν) = μ ∧
    Ergodic (fun w : ℕ → State n k => fun t => w (t + 1))
      (Measure.map (fun q : State n k × (ℕ → Ξ) => trajectory F G q.1 q.2)
        (μ.prod (noiseLaw ν)))

/-- Expected logarithmic fitness at a state. -/
noncomputable def meanLogFitness {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (z : State n k) (i : Fin n) : ℝ :=
  ∫ ξ, Real.log (F z ξ i : ℝ) ∂ν

/-- The invasion rate of species `i` at `μ`, for the environment law `ν` and fitnesses `F`: the
`μ`-integral of $\mathrm{meanLogFitness}\ \nu\ F\ z\ i$ over states `z`, with finiteness expressed
by the theorem's integrability binders. -/
noncomputable def invasionRate {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (μ : Measure (State n k)) (i : Fin n) : ℝ :=
  ∫ z, meanLogFitness ν F z i ∂μ

/-- The factor in the Lyapunov estimate at state `z` and environment `ξ`, for fitnesses `F`: the
largest of the fitnesses $F\ z\ \xi\ i$ and their inverses $(F\ z\ \xi\ i)^{-1}$ over all species
`i`, raised to the power `γ₃`. -/
noncomputable def fitnessControl {n k : ℕ} {Ξ : Type*}
    (F : State n k → Ξ → Fin n → ℝ≥0) (γ₃ : ℝ) (z : State n k) (ξ : Ξ) : ℝ :=
  ((sSup (Set.range (fun i => max (F z ξ i) (F z ξ i)⁻¹)) : ℝ≥0) : ℝ) ^ γ₃

/-- `w` is accessible from `z`: for every neighbourhood `U` of `w` there is a time `t`, which may
depend on `U`, at which the process started at `z` lies in `U` with positive probability. -/
def Accessible {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (z w : State n k) : Prop :=
  ∀ U ∈ 𝓝 w, ∃ t : ℕ, 0 < pathLaw ν F G z {q | q t ∈ U}

/-- The logarithm of the minimum density at time `t`, divided by `t`, as an extended real. Time zero
is assigned zero; at every positive time, a zero density gives negative infinity. -/
noncomputable def minLogGrowth {n k : ℕ} (q : ℕ → State n k) (t : ℕ) : EReal :=
  if t = 0 then 0 else
    (((t : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (minDensity (q t) : ℝ≥0∞)

/-- **Extinction from negative weighted invasion rates.** Under the Lyapunov estimates,
Assumption 2.2 and accessibility of the extinction set, negative positively weighted invasion
rates on every boundary ergodic invariant probability measure imply a uniform, almost-sure
exponential upper bound on the minimum species density, including boundary initial states.
There is at least one species; real exponents are unrestricted positive real numbers.
The integrability binders spell out the finite expectations and invasion rates in the source.
The sum of squared centered logarithmic fitness coordinates is the squared Euclidean norm.

Source: A. Hening, D. H. Nguyen and P. Chesson, "A general theory of coexistence and extinction
for stochastic ecological communities", Journal of Mathematical Biology 82 (2021), article 56,
Assumption 2.2 and the extinction theorem, https://doi.org/10.1007/s00285-021-01606-1. -/
theorem_wanted extinction_of_negative_weighted_invasion
    (n k : ℕ) (hn : 0 < n) {Ξ : Type*}
    [TopologicalSpace Ξ] [PolishSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (F : State n k → Ξ → Fin n → ℝ≥0) (G : State n k → Ξ → Fin k → ℝ)
    (hFpos : ∀ z ξ i, 0 < F z ξ i)
    (hFcont : ∀ ξ i, Continuous (fun z => F z ξ i))
    (hFmeas : ∀ i, Measurable (fun q : State n k × Ξ => F q.1 q.2 i))
    (hGcont : ∀ ξ, Continuous (fun z => G z ξ))
    (hGmeas : Measurable (fun q : State n k × Ξ => G q.1 q.2))
    (V : State n k → ℝ≥0) (hVmeas : Measurable V)
    (ρ C γ₁ γ₃ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₃ : 0 < γ₃)
    (hVlower : ∀ z, densityNorm z ^ γ₁ + 1 ≤ (V z : ℝ))
    (hVcoercive : ∀ B : ℝ, ∃ R : ℝ, ∀ z, R ≤ stateNorm z → B ≤ (V z : ℝ))
    (hweightedInt : ∀ z, Integrable
      (fun ξ => (V (update F G z ξ) : ℝ) * fitnessControl F γ₃ z ξ) ν)
    (hweightedDrift : ∀ z,
      (∫ ξ, (V (update F G z ξ) : ℝ) * fitnessControl F γ₃ z ξ ∂ν) ≤
        ρ * (V z : ℝ) + C)
    (φ : State n k → ℝ) (hφpos : ∀ z, 0 < φ z)
    (Cφ δφ : ℝ) (hCφ : 0 < Cφ) (hδφ : 0 < δφ)
    (hVint : ∀ z, Integrable (fun ξ => (V (update F G z ξ) : ℝ)) ν)
    (hlogInt : ∀ z i, Integrable (fun ξ => Real.log (F z ξ i : ℝ)) ν)
    (hVvarianceInt : ∀ z, Integrable
      (fun ξ => ((V (update F G z ξ) : ℝ) -
        ∫ η, (V (update F G z η) : ℝ) ∂ν) ^ 2) ν)
    (hlogVarianceInt : ∀ z, Integrable
      (fun ξ => ∑ i, (Real.log (F z ξ i : ℝ) - meanLogFitness ν F z i) ^ 2) ν)
    (hdrift : ∀ z, (∫ ξ, (V (update F G z ξ) : ℝ) ∂ν) ≤
      (V z : ℝ) - φ z + Cφ)
    (hfluctuation : ∀ z,
      (∫ ξ, ((V (update F G z ξ) : ℝ) -
        ∫ η, (V (update F G z η) : ℝ) ∂ν) ^ 2 ∂ν) +
      (∫ ξ, ∑ i, (Real.log (F z ξ i : ℝ) - meanLogFitness ν F z i) ^ 2 ∂ν) ≤
        δφ * φ z)
    (haccessible : ∀ z : State n k, minDensity z ≠ 0 →
      ∃ w : State n k, minDensity w = 0 ∧ Accessible ν F G z w)
    (hinvasionInt : ∀ μ : Measure (State n k), IsErgodicInvariant ν F G μ →
      ∀ i, Integrable (fun z => meanLogFitness ν F z i) μ)
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hnegative : ∀ μ : Measure (State n k), IsErgodicInvariant ν F G μ →
      μ {z | minDensity z = 0} = 1 → ∑ i, p i * invasionRate ν F μ i < 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ z : State n k,
      ∀ᵐ q ∂pathLaw ν F G z,
        Filter.limsup (fun t : ℕ => minLogGrowth q t) atTop ≤ (-(α : EReal))

end WantedExt.Biology.WeightedInvasionExtinctionWanted
