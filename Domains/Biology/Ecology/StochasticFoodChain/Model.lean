/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace WantedExt.Biology.StochasticFoodChainWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction

abbrev State (n : ℕ) := Fin n → ℝ

/-- **Coordinate of a state, set to zero beyond the last species.**
For a state `x` of `n` species, `coordinate x k` is the coordinate `x k` when `k < n` and
`0` when `k ≥ n`. Species indices are zero-based; truncation sizes and invasion indices
are one-based. -/
def coordinate {n : ℕ} (x : State n) (k : ℕ) : ℝ :=
  if h : k < n then x ⟨k, h⟩ else 0

def openOrthant (n : ℕ) : Set (State n) := {x | ∀ k, 0 < x k}

def closedOrthant (n : ℕ) : Set (State n) := {x | ∀ k, 0 ≤ x k}

def face (n j : ℕ) : Set (State n) :=
  {x | ∀ k, (k.val < j → 0 < x k) ∧ (j ≤ k.val → x k = 0)}

structure Coefficients (n : ℕ) where
  rates : State n
  efficiency : State n
  attack : State n
  selfLimitation : ℝ

def Coefficients.Positive {n : ℕ} (a : Coefficients n) : Prop :=
  0 < a.selfLimitation ∧ (∀ k, 0 < a.rates k) ∧
    (∀ k, 0 < k.val → 0 < a.efficiency k) ∧
    (∀ k, k.val + 1 < n → 0 < a.attack k) ∧
    (∀ k, k.val + 1 = n → a.attack k = 0)

def covariance {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Γ.transpose * Γ

def noiseVariance {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  coordinate (fun i => covariance Γ i i) k

def preyGrowth {n : ℕ} (a : Coefficients n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  coordinate a.rates 0 - noiseVariance Γ 0 / 2

def predatorDeath {n : ℕ} (a : Coefficients n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  coordinate a.rates k + noiseVariance Γ k / 2

def correctedGrowth {n : ℕ} (a : Coefficients n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if k = 0 then preyGrowth a Γ else -predatorDeath a Γ k

/-- **Coefficient matrix of the truncated equilibrium equations.**
The `j × j` matrix `M` (zero-based indices) with `M 0 0 = a.selfLimitation`,
`M i (i + 1) = a.attack i`, `M (i + 1) i = -a.efficiency (i + 1)` and all other entries `0`;
coefficients with index `≥ n` are read as `0`. Its rows are the linear parts of the
equilibrium equations of the first `j` species, with their signs reversed. -/
def equilibriumMatrix {n : ℕ} (a : Coefficients n) (j : ℕ) :
    Matrix (Fin j) (Fin j) ℝ := fun i k =>
  if i.val = 0 ∧ k.val = 0 then a.selfLimitation
  else if k.val = i.val + 1 then coordinate a.attack i.val
  else if i.val = k.val + 1 then -coordinate a.efficiency i.val
  else 0

/-- **Equilibrium of the food chain truncated to its first `j` species.**
`equilibrium a Γ j k` is entry `k` (zero-based) of `M⁻¹ r`, where `M = equilibriumMatrix a j`
and `r i = correctedGrowth a Γ i` for `i < j`, and `0` when `k ≥ j`. -/
def equilibrium {n : ℕ} (a : Coefficients n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) : ℝ :=
  coordinate (Matrix.mulVec (equilibriumMatrix a j)⁻¹
    (fun i => correctedGrowth a Γ i.val)) k

def invasion {n : ℕ} (a : Coefficients n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : ℝ :=
  if j = 1 then preyGrowth a Γ
  else -predatorDeath a Γ (j - 1) +
    coordinate a.efficiency (j - 1) * equilibrium a Γ (j - 1) (j - 2)

def logDrift {n : ℕ} (a : Coefficients n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (x : State n) (k : Fin n) : ℝ :=
  correctedGrowth a Γ k.val - a.attack k * coordinate x (k.val + 1) +
    if k.val = 0 then -a.selfLimitation * x k
    else a.efficiency k * coordinate x (k.val - 1)

/-- **Solutions of the stochastic Lotka–Volterra food chain, in logarithmic form.**
`X t x ω` is the state at time `t` from `x`. The model is `dX_k = X_k (μ_k(X) dt + dE_k)`,
`E_k = ∑ l, Γ l k * B_l`, with `μ_0(y) = r_0 - c * y_0 - α_0 * y_1` and
`μ_k(y) = -r_k + e_k * y_(k-1) - α_k * y_(k+1)` for `k ≥ 1` (`y_n = 0`), where
`r = a.rates`, `c = a.selfLimitation`, `α = a.attack`, `e = a.efficiency`. The predicate
asks that `X` is jointly measurable in `(t, x, ω)` and that, for every `x` with
nonnegative coordinates, each `X t x · k` is integrable and almost surely the path
`t ↦ X t x ω` is continuous, starts at `x`, keeps each coordinate with `x k = 0` at `0`,
and keeps each coordinate with `x k > 0` positive with
`log X_k(t) = log x_k + ∫₀ᵗ logDrift a Γ (X s) k ds + E_k(t)` (Itô's formula; `logDrift`
is `μ_k` minus `(Γᵀ * Γ) k k / 2`). -/
def IsFoodChain {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → State n → Ω → State n) : Prop :=
  Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2) ∧
    (∀ x ∈ closedOrthant n, ∀ t k, Integrable (fun ω => X t x ω k) P) ∧
    ∀ x ∈ closedOrthant n, ∀ᵐ ω ∂P,
      Continuous (fun t => X t x ω) ∧ X 0 x ω = x ∧
      ∀ t k, (x k = 0 → X t x ω k = 0) ∧
        (0 < x k → 0 < X t x ω k ∧
          Real.log (X t x ω k) = Real.log (x k) +
            (∫ s in (0 : ℝ)..(t : ℝ), logDrift a Γ (X s.toNNReal x ω) k) +
            ∑ l : Fin n, Γ l k * B l t ω)

def transitionLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → State n → Ω → State n) (t : ℝ≥0) (x : State n) :
    Measure (State n) := Measure.map (X t x) P

def averagedMean {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → State n → Ω → State n) (x : State n) (k : ℕ) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, coordinate (X s.toNNReal x ω) k ∂P

/-- **Time-average persistence in probability of the first `j` species from `x`.**
For every `ε > 0` there is a compact set `K` of states of `j` species with all
coordinates positive such that, for every `δ > 0` and all large `t`,
`(1/t) ∫₀ᵗ P(Y_s ∈ K) ds ≥ 1 - ε - δ`, where `Y_s` lists the first `j` coordinates of
`X s x`; equivalently `liminf_(t→∞) (1/t) ∫₀ᵗ P(Y_s ∈ K) ds ≥ 1 - ε`. The compact set
may depend on `x` and `ε`. -/
def TimeAveragePersistent {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → State n → Ω → State n) (x : State n) (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set (State j), IsCompact K ∧ K ⊆ openOrthant j ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ≥0 in atTop,
      1 - ε - δ ≤ (t : ℝ)⁻¹ *
        ∫ s in (0 : ℝ)..(t : ℝ),
          (P {ω | (fun i : Fin j => coordinate (X s.toNNReal x ω) i.val) ∈ K}).toReal

def InvariantOnFace {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → State n → Ω → State n) (j : ℕ) (π : Measure (State n)) : Prop :=
  IsProbabilityMeasure π ∧ π (face n j) = 1 ∧
    ∀ t A, MeasurableSet A → (∫⁻ x, transitionLaw P X t x A ∂π) = π A

def StrongPersistence {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → State n → Ω → State n) (π : Measure (State n)) : Prop :=
  InvariantOnFace P X n π ∧
    (∀ ν, InvariantOnFace P X n ν → ν = π) ∧
    ∀ x ∈ openOrthant n,
      Tendsto (fun t => tvDist (transitionLaw P X t x) π) atTop (𝓝 0)

/-- Normalized path occupation measure for positive times; the value at zero is unused. -/
def occupationMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → State n → Ω → State n) (x : State n) (ω : Ω) (t : ℝ≥0) :
    Measure (State n) :=
  Measure.map (fun s : ℝ => X s.toNNReal x ω)
    ((ENNReal.ofReal (t : ℝ))⁻¹ • volume.restrict (Set.Ioc 0 (t : ℝ)))

/-- **Weak convergence of the occupation measures of one path to `π`.**
For every bounded continuous `f`, `∫ f d(occupationMeasure X x ω t) → ∫ f dπ` as
`t → ∞`: the occupation measures of the path from `x` for the outcome `ω` converge weakly
to `π`. -/
def OccupationConverges {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → State n → Ω → State n) (x : State n) (ω : Ω)
    (π : Measure (State n)) : Prop :=
  ∀ f : State n →ᵇ ℝ,
    Tendsto (fun t => ∫ y, f y ∂occupationMeasure X x ω t) atTop (𝓝 (∫ y, f y ∂π))

def logRate {n : ℕ} {Ω : Type*} (X : ℝ≥0 → State n → Ω → State n)
    (x : State n) (ω : Ω) (k : ℕ) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * Real.log (coordinate (X t x ω) k)

end WantedExt.Biology.StochasticFoodChainWanted

end
