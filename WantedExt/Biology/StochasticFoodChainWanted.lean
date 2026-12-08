/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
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

/-- Species indices are zero-based; truncation sizes and invasion indices are one-based. -/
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

/-- The truncated equilibrium equations, with their signs reversed. -/
def equilibriumMatrix {n : ℕ} (a : Coefficients n) (j : ℕ) :
    Matrix (Fin j) (Fin j) ℝ := fun i k =>
  if i.val = 0 ∧ k.val = 0 then a.selfLimitation
  else if k.val = i.val + 1 then coordinate a.attack i.val
  else if i.val = k.val + 1 then -coordinate a.efficiency i.val
  else 0

/-- Under positive coefficients and `1 ≤ j ≤ n`, this inverse gives the unique solution
of the source's truncated linear system, including the one-species system. -/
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

/-- Integral form of the multiplicative-noise SDE after applying Itô's formula to
`log X_k`. Zero coordinates are absorbing. Positive coordinates remain positive.
Joint measurability, continuous paths, and finite-time first moments specify the
usual global solution class; there is no totalized stochastic integral here. -/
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

/-- For a fixed initial state `x`, the eventual lower bounds are equivalent to the
source's liminf inequality. The compact set may depend on `x` and `ε`. -/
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

/-- The bounded-continuous-test-function characterization of weak convergence.
For occupation measures the measures are probabilities at every positive time. -/
def OccupationConverges {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → State n → Ω → State n) (x : State n) (ω : Ω)
    (π : Measure (State n)) : Prop :=
  ∀ f : State n →ᵇ ℝ,
    Tendsto (fun t => ∫ y, f y ∂occupationMeasure X x ω t) atTop (𝓝 (∫ y, f y ∂π))

def logRate {n : ℕ} {Ω : Type*} (X : ℝ≥0 → State n → Ω → State n)
    (x : State n) (ω : Ω) (k : ℕ) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * Real.log (coordinate (X t x ω) k)

/-- **Persistence and extinction thresholds for stochastic Lotka–Volterra food chains.**
Positive final invasion rate gives time-average persistence and positive equilibrium
means; positive-definite environmental covariance additionally gives strong persistence
and the stationary means. A positive invasion rate followed by a nonpositive one gives
persistence of the truncated chain and extinction of higher predators in averaged mean.
For two species, the two stated invasion regimes determine almost-sure weak limits of
occupation measures and logarithmic extinction rates.

The source's Gard–Hallam threshold inequalities are expressed using invasion rates:
`invasion a Γ j` has the same sign as `tildeκ(j)` and the last coordinate of the
`j`-species equilibrium. Thus both strict and non-strict threshold conditions are
unchanged. The prey-only stationary law is embedded in the full state space on `face n 1`.
`IsFoodChain` supplies the standard measurable, continuous global solution class with
finite-time first moments. Independent Brownian coordinate processes specify a standard
vector Brownian motion, and `covariance Γ = Γ.transpose * Γ` specifies its environmental
covariance. The logarithmic integral equations are equivalent to the displayed Itô SDE
on positive coordinates. No predator self-limitation term is present.

Alexandru Hening and Dang H. Nguyen, "Stochastic Lotka–Volterra food chains",
Journal of Mathematical Biology 77 (2018), 135–163,
https://doi.org/10.1007/s00285-017-1192-8;
arXiv:1703.04809 (2017), Section 1, Theorems 1.1–1.2, Definitions 1.1–1.5,
Remarks 1.3–1.5; Section 3, Lemmas 3.2–3.6; Section 4, Lemma 4.1 and Remark 4.1,
https://doi.org/10.48550/arXiv.1703.04809. -/
public theorem_wanted persistence_extinction {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients n) (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (X : ℝ≥0 → State n → Ω → State n) (hX : IsFoodChain P a Γ B X) :
    (0 < invasion a Γ n →
      (∀ x ∈ openOrthant n, TimeAveragePersistent P X x n) ∧
      (∀ x ∈ openOrthant n, ∀ k : Fin n,
        0 < equilibrium a Γ n k.val ∧
        Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ n k.val))) ∧
      ((covariance Γ).PosDef → ∃ π : Measure (State n), StrongPersistence P X π ∧
        ∀ k : Fin n, Integrable (fun y => y k) π ∧
          (∫ y, y k ∂π) = equilibrium a Γ n k.val)) ∧
    (∀ j : ℕ, 1 ≤ j → j < n → 0 < invasion a Γ j → invasion a Γ (j + 1) ≤ 0 →
      (∀ x ∈ openOrthant n, TimeAveragePersistent P X x j) ∧
      ∀ x ∈ openOrthant n,
        (∀ k : Fin n, k.val < j → 0 < equilibrium a Γ j k.val ∧
          Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ j k.val))) ∧
        (∀ k : Fin n, j ≤ k.val → Tendsto (averagedMean P X x k.val) atTop (𝓝 0))) ∧
    (n = 2 →
      (invasion a Γ 1 ≤ 0 → ∀ x ∈ openOrthant n, ∀ᵐ ω ∂P,
        OccupationConverges X x ω (Measure.dirac (0 : State n)) ∧
        Tendsto (logRate X x ω 0) atTop (𝓝 (preyGrowth a Γ)) ∧
        Tendsto (logRate X x ω 1) atTop (𝓝 (-predatorDeath a Γ 1))) ∧
      (0 < invasion a Γ 1 → invasion a Γ 2 < 0 →
        ∃ π : Measure (State n), InvariantOnFace P X 1 π ∧
          (∀ ν, InvariantOnFace P X 1 ν → ν = π) ∧
          ∀ x ∈ openOrthant n, ∀ᵐ ω ∂P,
            OccupationConverges X x ω π ∧
            Tendsto (logRate X x ω 1) atTop (𝓝 (invasion a Γ 2))))

end WantedExt.Biology.StochasticFoodChainWanted

end
