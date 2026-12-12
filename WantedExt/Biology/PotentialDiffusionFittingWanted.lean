/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.Statistics.Resampling.BootstrapMeanCLT
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Order.Filter.Extr

/-! # Potential-driven diffusion fitted to unpaired cell snapshots -/

@[expose] public section

namespace WantedExt.Biology.PotentialDiffusionFittingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal NNReal

abbrev CellState (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The empirical probability distribution `(1/m) ∑_{j<m} δ_{x_j}` of a nonempty cell snapshot
`x₀, …, x_{m-1}`. -/
noncomputable def snapshotLaw (k m : ℕ) (x : ℕ → CellState k) (hm : 0 < m) :
    ProbabilityMeasure (CellState k) :=
  ⟨empiricalLaw x m, isProbabilityMeasure_empiricalLaw x hm⟩

/-- The data of a simulation: a path `X` and a Brownian motion `W` in `ℝᵏ`, indexed by time
`t ≥ 0`, and for each observation interval `i` the noises `Zᵢʳ`, the numerical trajectory `Yᵢʳ`
and the predicted law at the end of the interval. `ModelsPotential` states the conditions on these
fields; this structure holds the raw data. -/
structure DiffusionSimulation (k n : ℕ) (Ω : Type*) where
  path : ℝ≥0 → Ω → CellState k
  brownian : ℝ≥0 → Ω → CellState k
  noise : Fin n → ℕ → Ω → CellState k
  trajectory : Fin n → ℕ → Ω → CellState k
  predicted : Fin n → ProbabilityMeasure (CellState k)

/-- The potential `Ψ` drives the diffusion `dX = -∇Ψ(X) dt + √(2σ²) dW` and its Euler–Maruyama
simulation. `Ψ` is differentiable. The path `X` is measurable at each time and almost surely
continuous, and almost surely, for every `t ≥ 0`, the drift is integrable on `[0, t]` and
`X(t) = X(0) - ∫₀ᵗ ∇Ψ(X(s)) ds + √(2σ²) W(t)`, where the coordinates of `W` are independent
standard Brownian motions in the Euclidean orthonormal coordinate system, `W` is independent of
`X(0)`, and `X(0)` has law `observed 0`. On the interval from `tᵢ` to `tᵢ₊₁` the simulation starts
from `Yᵢ⁰` with law `observed i`, independent of independent standard Gaussians `Zᵢ⁰, Zᵢ¹, …`, and
takes `stepsᵢ` steps `Yᵢʳ⁺¹ = Yᵢʳ - Δtᵢ ∇Ψ(Yᵢʳ) + √(2σ²Δtᵢ) Zᵢʳ` with
`Δtᵢ = (tᵢ₊₁ - tᵢ) / stepsᵢ`; `predicted i` is the law of `Yᵢ^(stepsᵢ)`. -/
def ModelsPotential (k n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) (Ψ : CellState k → ℝ) (σ : ℝ)
    (time : Fin (n + 1) → ℝ≥0) (steps : Fin n → ℕ)
    (observed : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (model : DiffusionSimulation k n Ω) : Prop :=
  Differentiable ℝ Ψ ∧
  (∀ t, AEMeasurable (model.path t) P) ∧
  (∀ᵐ ω ∂P, Continuous (fun t => model.path t ω)) ∧
  (∀ c : Fin k, IsBrownianReal (fun t ω => model.brownian t ω c) P) ∧
  iIndepFun (fun c : Fin k => fun ω t => model.brownian t ω c) P ∧
  IndepFun (model.path 0) (fun ω t => model.brownian t ω) P ∧
  HasLaw (model.path 0) (observed 0 : Measure (CellState k)) P ∧
  (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ => -gradient Ψ (model.path s.toNNReal ω))
      volume 0 (t : ℝ) ∧
    model.path t ω = model.path 0 ω +
      (∫ s in (0 : ℝ)..(t : ℝ), -gradient Ψ (model.path s.toNNReal ω)) +
      Real.sqrt (2 * σ ^ 2) • model.brownian t ω) ∧
  (∀ i, iIndepFun (model.noise i) P) ∧
  (∀ i r, HasLaw (model.noise i r) (stdGaussian (CellState k)) P) ∧
  (∀ i, IndepFun (model.trajectory i 0) (fun ω r => model.noise i r ω) P) ∧
  (∀ i, HasLaw (model.trajectory i 0) (observed i.castSucc : Measure (CellState k)) P) ∧
  (∀ i r, r < steps i → ∀ᵐ ω ∂P,
    let Δt : ℝ := ((time i.succ : ℝ) - (time i.castSucc : ℝ)) / steps i
    model.trajectory i (r + 1) ω = model.trajectory i r ω +
      Δt • (-gradient Ψ (model.trajectory i r ω)) +
      Real.sqrt (2 * σ ^ 2 * Δt) • model.noise i r ω) ∧
  (∀ i, HasLaw (model.trajectory i (steps i))
    (model.predicted i : Measure (CellState k)) P)

/-- The loss `∑ᵢ₌₁ⁿ W₂(ρ̂(tᵢ), ρ_Ψ(tᵢ))² + τ ∑ⱼ Ψ(xⱼ) / σ²`, as an extended real: for each of
the `n` observation times after the initial snapshot, the squared quadratic Wasserstein distance
between the observed law `ρ̂(tᵢ)` and the law `ρ_Ψ(tᵢ)` predicted from the previous time, plus
`τ / σ²` times the sum of `Ψ` over the cells `xⱼ` of the final snapshot. An infinite transport
cost gives `+∞`. -/
noncomputable def fittingLoss (k n : ℕ) (σ τ : ℝ)
    (count : Fin (n + 1) → ℕ) (cells : Fin (n + 1) → ℕ → CellState k)
    (observed : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (predicted : (CellState k → ℝ) → Fin n → ProbabilityMeasure (CellState k))
    (Ψ : CellState k → ℝ) : EReal :=
  (∑ i : Fin n, (wasserstein 2 (observed i.succ) (predicted Ψ i) ^ 2).toEReal) +
    ((τ * ∑ j ∈ Finset.range (count (Fin.last n)),
      Ψ (cells (Fin.last n) j) / σ ^ 2 : ℝ) : EReal)

/-- Define the set of potentials fitted to unpaired single-cell time series by
potential-driven diffusion and a squared quadratic Wasserstein loss, with entropic
weight `τ ≥ 0` and final-time regularizer `τ ∑ⱼ Ψ(xⱼ) / σ²`.

The observations have only specified time marginals; no cross-time cell pairing is used.
Time zero is the initial snapshot, followed by `n ≥ 1` (`hn`) strictly increasing observation
times.
Nonempty snapshots, positive numerical step counts, nonzero noise variance, and
differentiability make the empirical laws, time steps, denominator, and gradient meaningful.
`ModelsPotential` records both the continuous SDE and the numerical simulation; it does
not identify an Euler–Maruyama approximation with the exact diffusion law.

This is a definition of the fitting criterion, with membership in the admissible class
required separately from `IsMinOn`. It asserts no existence or uniqueness of a minimizer.
The extended real objective agrees with the stated real objective when transport costs
are finite, and retains positive infinity otherwise.

Source: G. H. T. Yeo, S. D. Saksena and D. K. Gifford, "Generative modeling of single-cell
time series with PRESCIENT enables prediction of cell trajectories with interventions",
Nature Communications 12 (2021), Methods, Equations (1)–(3),
https://doi.org/10.1038/s41467-021-23518-w. -/
public def_wanted fittedPotentials (k n : ℕ) (hn : 0 < n)
    (Ω ΩObs : Type*) [MeasurableSpace Ω] [MeasurableSpace ΩObs]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PObs : Measure ΩObs) [IsProbabilityMeasure PObs]
    (σ τ : ℝ) (hσ : 0 < σ ^ 2) (hτ : 0 ≤ τ)
    (time : Fin (n + 1) → ℝ≥0) (htime : StrictMono time) (htimeZero : time 0 = 0)
    (steps : Fin n → ℕ) (hsteps : ∀ i, 0 < steps i)
    (count : Fin (n + 1) → ℕ) (hcount : ∀ i, 0 < count i)
    (ρ : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (samples : Fin (n + 1) → ℕ → ΩObs → CellState k) (ωObs : ΩObs)
    (hsamples : ∀ i j, j < count i → HasLaw (samples i j) (ρ i : Measure (CellState k)) PObs)
    (K : Set (CellState k → ℝ))
    (model : (CellState k → ℝ) → DiffusionSimulation k n Ω)
    (hmodel : ∀ Ψ ∈ K, ModelsPotential k n Ω P Ψ σ time steps
      (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i)) (model Ψ)) :
    { fitted : Set (CellState k → ℝ) // ∀ Ψ, Ψ ∈ fitted ↔
      Ψ ∈ K ∧ IsMinOn
        (fittingLoss k n σ τ count (fun i j => samples i j ωObs)
          (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i))
          (fun Ψ i => (model Ψ).predicted i)) K Ψ }

end WantedExt.Biology.PotentialDiffusionFittingWanted
