/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
public import WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace WantedExt.Biology.PairwiseClosureExactnessWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
open scoped BigOperators Topology

/-- The pair count `[AB]`: the number of ordered edges `(v, w)` with `v ≠ w`, `v` in state `A` and
`w` in state `B` under the configuration `x`. Self-loops are excluded; parallel edges count with
their multiplicity. -/
noncomputable def pairs (N : ℕ) (d : Fin N → ℕ) (p : Matching d)
    (x : Fin N → Fin 3) (A B : Fin 3) : ℕ := by
  classical
  exact ∑ v : Fin N, ∑ w : Fin N,
    if v ≠ w ∧ x v = A ∧ x w = B then mult p v w else 0

/-- The triple count `[ABC]`: the number of paths `v – w – z` through three distinct vertices with
`v` in state `A`, `w` in state `B` and `z` in state `C` under the configuration `x`; each choice of
an edge between `v` and `w` and of an edge between `w` and `z` counts once, so parallel edges count
with their multiplicity. -/
noncomputable def triples (N : ℕ) (d : Fin N → ℕ) (p : Matching d)
    (x : Fin N → Fin 3) (A B C : Fin 3) : ℕ := by
  classical
  exact ∑ v : Fin N, ∑ w : Fin N, ∑ z : Fin N,
    if v ≠ w ∧ w ≠ z ∧ v ≠ z ∧ x v = A ∧ x w = B ∧ x z = C
      then mult p v w * mult p w z else 0

/-- Right-continuous finite-state paths with left limits on nonnegative time. -/
def StepPaths (Ω : Type*) (N : ℕ) (X : ℝ → Ω → Fin N → Fin 3) : Prop :=
  (∀ ω t, 0 ≤ t → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Set.Ico t (t + δ), X u ω = X t ω) ∧
  (∀ ω t, 0 < t → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Set.Ioo (max 0 (t - δ)) t,
      ∀ v ∈ Set.Ioo (max 0 (t - δ)) t, X u ω = X v ω)

/-- The SIR epidemic on a uniform random configuration-model graph, with vertex states coded `0`
(susceptible), `1` (infectious) and `2` (recovered). The pairing `G` is uniform over all pairings of
the half-edges and independent of the initial states, in which each vertex is independently
susceptible with probability `s₀` and otherwise infectious (none recovered). Sample paths are
right-continuous with left limits on `t ≥ 0`. Given the pairing and the states at any finitely many
earlier times `u_j ≤ s`, the state at time `s + t` has transition matrix `exp(t Q)` from the state
at time `s`, where `Q` is the rate matrix in which a susceptible vertex becomes infectious at rate
`β` times its number of edges to infectious vertices and an infectious vertex recovers at rate `γ`.
-/
def ConfigurationSIR (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (d : Fin N → ℕ) (G : Ω → Matching d)
    (X : ℝ → Ω → Fin N → Fin 3) (β γ s₀ : ℝ) : Prop :=
  StepPaths Ω N X ∧
  (∀ p, MeasurableSet {ω | G ω = p}) ∧
  (∀ t, 0 ≤ t → ∀ x, MeasurableSet {ω | X t ω = x}) ∧
  (∀ p x, P.real {ω | G ω = p ∧ X 0 ω = x} =
    (1 / (Nat.card (Matching d) : ℝ)) *
      ∏ v : Fin N, (if x v = 0 then s₀ else if x v = 1 then 1 - s₀ else 0)) ∧
  ∀ (m : ℕ) (u : Fin m → ℝ) (a : Fin m → Fin N → Fin 3)
    (s t : ℝ) (p : Matching d) (x y : Fin N → Fin 3),
    0 ≤ s → 0 ≤ t → (∀ j, 0 ≤ u j ∧ u j ≤ s) →
    P.real {ω | G ω = p ∧ X s ω = x ∧ (∀ j, X (u j) ω = a j) ∧ X (s + t) ω = y} =
      P.real {ω | G ω = p ∧ X s ω = x ∧ ∀ j, X (u j) ω = a j} *
        NormedSpace.exp (t • sirRateMatrix (mult p) β γ) x y

/-- A sequence of degree sequences approximating the degree law `ν`: every graph has at least one
vertex and an even number of half-edges, the number of vertices tends to infinity, for every `k` the
fraction of vertices of degree `k` tends to `ν {k}`, and the mean squared degree tends to the second
moment of `ν`. The second-moment condition excludes a vanishing fraction of very high degrees that
the degree law cannot see. -/
def DegreeApproximation (ν : Measure ℕ) (size : ℕ → ℕ)
    (d : (j : ℕ) → Fin (size j) → ℕ) : Prop :=
  (∀ j, 0 < size j ∧ Even (∑ v, d j v)) ∧
  Filter.Tendsto size Filter.atTop Filter.atTop ∧
  (∀ k : ℕ, Filter.Tendsto
    (fun j => (∑ v : Fin (size j), if d j v = k then (1 : ℝ) else 0) / size j)
    Filter.atTop (𝓝 (ν.real {k}))) ∧
  Filter.Tendsto (fun j => (∑ v : Fin (size j), (d j v : ℝ) ^ 2) / size j)
    Filter.atTop (𝓝 (∫ k : ℕ, (k : ℝ) ^ 2 ∂ν))

/-- Uniform convergence in probability on compact time intervals: `f_j → g` uniformly on `[0, T]` in
probability, for every `T ≥ 0`. The event formulation avoids taking a real supremum of a potentially
unbounded family. -/
def UCP (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → ℝ → Ω → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun j => P {ω | ∃ t ∈ Set.Icc 0 T, ε ≤ |f j t ω - g t|})
      Filter.atTop (𝓝 0)

/-- The pairwise closure term `κ · [AS] · [SI] / [S]`, set to `0` when `[S] = 0`. -/
noncomputable def closureTerm (κ S AS SI : ℝ) : ℝ := if S = 0 then 0 else κ * AS * SI / S

def ExactClosure (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (size : ℕ → ℕ) (d : (j : ℕ) → Fin (size j) → ℕ)
    (G : (j : ℕ) → Ω → Matching (d j))
    (X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3) (κ : ℝ) : Prop :=
  ∀ A ∈ ({0, 1} : Set (Fin 3)), UCP Ω P
    (fun j t ω =>
      ((triples (size j) (d j) (G j ω) (X j t ω) A 0 1 : ℝ) -
        closureTerm κ (count 0 (X j t ω))
          (pairs (size j) (d j) (G j ω) (X j t ω) A 0)
          (pairs (size j) (d j) (G j ω) (X j t ω) 0 1)) / size j)
    (fun _ => 0)

noncomputable def ψ₁ (ν : Measure ℕ) : ℝ → ℝ :=
  derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1)

noncomputable def ψ₂ (ν : Measure ℕ) : ℝ → ℝ :=
  derivWithin (ψ₁ ν) (Set.Icc (0 : ℝ) 1)

structure PairCurve where
  s : ℝ → ℝ
  ss : ℝ → ℝ
  si : ℝ → ℝ
  i : ℝ → ℝ

structure EdgeCurve where
  θ : ℝ → ℝ
  φI : ℝ → ℝ
  i : ℝ → ℝ

structure VolzCurve where
  θ : ℝ → ℝ
  pS : ℝ → ℝ
  pI : ℝ → ℝ
  i : ℝ → ℝ

structure DSACurve where
  xθ : ℝ → ℝ
  xSS : ℝ → ℝ
  xSI : ℝ → ℝ
  xS : ℝ → ℝ
  xI : ℝ → ℝ

def SamePairs (x y : PairCurve) : Prop :=
  ∀ t, 0 ≤ t → x.s t = y.s t ∧ x.ss t = y.ss t ∧ x.si t = y.si t ∧ x.i t = y.i t

def SameVolz (v w : VolzCurve) : Prop :=
  ∀ t, 0 ≤ t → v.θ t = w.θ t ∧ v.pS t = w.pS t ∧ v.pI t = w.pI t ∧ v.i t = w.i t

def SameDSA (z w : DSACurve) : Prop :=
  ∀ t, 0 ≤ t → z.xθ t = w.xθ t ∧ z.xSS t = w.xSS t ∧ z.xSI t = w.xSI t ∧
    z.xS t = w.xS t ∧ z.xI t = w.xI t

def PairInitial (s₀ μ : ℝ) (x : PairCurve) : Prop :=
  x.s 0 = s₀ ∧ x.ss 0 = s₀ ^ 2 * μ ∧ x.si 0 = s₀ * (1 - s₀) * μ ∧
    x.i 0 = 1 - s₀ ∧ ∀ t, 0 ≤ t → 0 < x.s t ∧ 0 ≤ x.ss t ∧ 0 ≤ x.si t ∧ 0 ≤ x.i t

def UnclosedPairwise (β γ : ℝ) (x : PairCurve) (ssi isi : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt x.s (-β * x.si t) (Set.Ici 0) t ∧
    HasDerivWithinAt x.si (β * (ssi t - isi t) - (β + γ) * x.si t) (Set.Ici 0) t ∧
    HasDerivWithinAt x.ss (-2 * β * ssi t) (Set.Ici 0) t ∧
    HasDerivWithinAt x.i (β * x.si t - γ * x.i t) (Set.Ici 0) t

def ClosedPairwise (κ β γ s₀ μ : ℝ) (x : PairCurve) : Prop :=
  PairInitial s₀ μ x ∧ UnclosedPairwise β γ x
    (fun t => closureTerm κ (x.s t) (x.ss t) (x.si t))
    (fun t => closureTerm κ (x.s t) (x.si t) (x.si t))

noncomputable def EdgeBased (ν : Measure ℕ) (β γ s₀ : ℝ) (e : EdgeCurve) : Prop :=
  e.θ 0 = 1 ∧ e.φI 0 = 1 - s₀ ∧ e.i 0 = 1 - s₀ ∧
  ∀ t, 0 ≤ t →
    0 < e.θ t ∧ e.θ t ≤ 1 ∧ 0 ≤ e.φI t ∧ 0 ≤ e.i t ∧
    HasDerivWithinAt e.θ (-β * e.φI t) (Set.Ici 0) t ∧
    HasDerivWithinAt e.φI
      (β * e.φI t * s₀ * ψ₂ ν (e.θ t) / ψ₁ ν 1 - (β + γ) * e.φI t) (Set.Ici 0) t ∧
    HasDerivWithinAt e.i
      (β * s₀ * ψ₁ ν (e.θ t) * e.φI t - γ * e.i t) (Set.Ici 0) t

noncomputable def edgePairs (ν : Measure ℕ) (s₀ : ℝ) (e : EdgeCurve) : PairCurve :=
  ⟨fun t => s₀ * pgf id ν (e.θ t),
   fun t => s₀ ^ 2 * (ψ₁ ν (e.θ t)) ^ 2 / ψ₁ ν 1,
   fun t => s₀ * ψ₁ ν (e.θ t) * e.φI t, e.i⟩

noncomputable def edgeVolz (ν : Measure ℕ) (s₀ : ℝ) (e : EdgeCurve) : VolzCurve :=
  ⟨e.θ, fun t => s₀ * ψ₁ ν (e.θ t) / (ψ₁ ν 1 * e.θ t),
    fun t => e.φI t / e.θ t, e.i⟩

noncomputable def Volz (ν : Measure ℕ) (β γ s₀ : ℝ) (v : VolzCurve) : Prop :=
  v.θ 0 = 1 ∧ v.pS 0 = s₀ ∧ v.pI 0 = 1 - s₀ ∧ v.i 0 = 1 - s₀ ∧
  ∀ t, 0 ≤ t →
    0 < v.θ t ∧ v.θ t ≤ 1 ∧ 0 ≤ v.pS t ∧ 0 ≤ v.pI t ∧ 0 ≤ v.i t ∧
    HasDerivWithinAt v.θ (-β * v.θ t * v.pI t) (Set.Ici 0) t ∧
    HasDerivWithinAt v.pS
      (β * v.pS t * v.pI t * (1 - v.θ t * ψ₂ ν (v.θ t) / ψ₁ ν (v.θ t)))
      (Set.Ici 0) t ∧
    HasDerivWithinAt v.pI
      (β * v.pI t * (v.pS t * v.θ t * ψ₂ ν (v.θ t) / ψ₁ ν (v.θ t) + v.pI t - 1) -
        γ * v.pI t) (Set.Ici 0) t ∧
    HasDerivWithinAt v.i
      (β * s₀ * v.θ t * ψ₁ ν (v.θ t) * v.pI t - γ * v.i t) (Set.Ici 0) t

def dsaPairs (z : DSACurve) : PairCurve :=
  ⟨z.xS, z.xSS, z.xSI, z.xI⟩

noncomputable def edgeDSA (ν : Measure ℕ) (s₀ : ℝ) (e : EdgeCurve) : DSACurve :=
  ⟨e.θ, fun t => s₀ ^ 2 * (ψ₁ ν (e.θ t)) ^ 2 / ψ₁ ν 1,
    fun t => s₀ * ψ₁ ν (e.θ t) * e.φI t,
    fun t => s₀ * pgf id ν (e.θ t), e.i⟩

/-- The dynamical survival analysis (DSA) system written with densities per vertex of the graph,
under independent susceptible seeding with probability `s₀` (`ψ` the degree generating function,
right derivatives at `t = 0`): `x_θ' = −β x_SI / (s₀ ψ'(x_θ))`,
`x_SS' = −2β x_SS x_SI ψ''(x_θ) / (s₀ ψ'(x_θ)²)`,
`x_SI' = β (x_SS − x_SI) x_SI ψ''(x_θ) / (s₀ ψ'(x_θ)²) − (β + γ) x_SI`, `x_S' = −β x_SI`,
`x_I' = β x_SI − γ x_I`, with `x_θ(0) = 1`, `x_SS(0) = s₀² ψ'(1)`, `x_SI(0) = s₀ (1 − s₀) ψ'(1)`,
`x_S(0) = s₀`, `x_I(0) = 1 − s₀`, and `0 < x_θ ≤ 1`, `x_S > 0`, `x_SS, x_SI, x_I ≥ 0` for `t ≥ 0`.
Kiss, Kenah and Rempała (2023), Eqs. (8)–(9), state the system per initially susceptible vertex,
with coefficients `ψ''(x_θ)/ψ'(x_θ)²` and `1/ψ'(x_θ)` and initial values `x_S(0) = 1`, `x_I(0) = ρ`,
`x_SS(0) = μ`, `x_SI(0) = μρ`. -/
noncomputable def DSA (ν : Measure ℕ) (β γ s₀ : ℝ) (z : DSACurve) : Prop :=
  z.xθ 0 = 1 ∧ z.xSS 0 = s₀ ^ 2 * ψ₁ ν 1 ∧
  z.xSI 0 = s₀ * (1 - s₀) * ψ₁ ν 1 ∧ z.xS 0 = s₀ ∧ z.xI 0 = 1 - s₀ ∧
  ∀ t, 0 ≤ t →
    0 < z.xθ t ∧ z.xθ t ≤ 1 ∧ 0 < z.xS t ∧
    0 ≤ z.xSS t ∧ 0 ≤ z.xSI t ∧ 0 ≤ z.xI t ∧
    HasDerivWithinAt z.xθ
      (-β * z.xSI t / (s₀ * ψ₁ ν (z.xθ t))) (Set.Ici 0) t ∧
    HasDerivWithinAt z.xSS
      (-2 * β * z.xSS t * z.xSI t / s₀ *
        (ψ₂ ν (z.xθ t) / (ψ₁ ν (z.xθ t)) ^ 2)) (Set.Ici 0) t ∧
    HasDerivWithinAt z.xSI
      (β * (z.xSS t - z.xSI t) * z.xSI t / s₀ *
        (ψ₂ ν (z.xθ t) / (ψ₁ ν (z.xθ t)) ^ 2) - (β + γ) * z.xSI t)
      (Set.Ici 0) t ∧
    HasDerivWithinAt z.xS (-β * z.xSI t) (Set.Ici 0) t ∧
    HasDerivWithinAt z.xI (β * z.xSI t - γ * z.xI t) (Set.Ici 0) t

noncomputable def EquivalentSystems (ν : Measure ℕ) (κ β γ s₀ : ℝ) : Prop :=
  (∀ x : PairCurve, ClosedPairwise κ β γ s₀ (ψ₁ ν 1) x ↔
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SamePairs x (edgePairs ν s₀ e)) ∧
  (∀ v : VolzCurve, Volz ν β γ s₀ v ↔
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SameVolz v (edgeVolz ν s₀ e)) ∧
  (∀ x : PairCurve, ClosedPairwise κ β γ s₀ (ψ₁ ν 1) x ↔
    ∃ z : DSACurve, DSA ν β γ s₀ z ∧ SamePairs x (dsaPairs z)) ∧
  (∀ z : DSACurve, DSA ν β γ s₀ z ↔
    ∃ e : EdgeCurve, EdgeBased ν β γ s₀ e ∧ SameDSA z (edgeDSA ν s₀ e))

/-- **Exactness of pairwise closure on configuration-model networks.** Uniformly paired
degree sequences converge in law and second moment to the probability degree law `ν`.
Initially, vertices are independently susceptible with probability `s₀ ∈ (0,1)` and otherwise
infectious. Positive mean degree and transmission exclude trivial epidemics; recovery has rate
`γ > 0`. These initialization and moment conditions make the configuration-model limit precise.
Assume either `ψ(0)>0`, `ψ'(0)>0` and finite second moment, or `ψ(u)=u^n` with `n>0`.
PGF derivatives are within `[0,1]`; integrability expresses actual moment finiteness.

For `κ ≥ 0`, both ordered-triple closure residuals divided by the number of vertices converge
uniformly in probability on every finite time interval exactly when `ν` is Poisson-type with
coefficient `κ`.
The coefficients are `(n-1)/n` for binomial (including regular), `1` for Poisson, and `(r+1)/r`
for negative binomial. Negative-binomial `p` is the failure probability. Degrees at most one
give identically zero connected triples, including the Bernoulli endpoint `κ=0`.
In the exact case the closed pairwise, edge-based, Volz, and dynamical-survival-analysis
systems agree. DSA uses the degree-dependent coefficient `ψ''(xθ)/ψ'(xθ)^2` from Eqs. (8)–(9),
with initial conditions and pair-density scaling adapted to independent susceptible seeding.
The edge-based correspondence matches susceptible, susceptible–susceptible,
susceptible–infectious and infectious densities. No unproved prerequisite characterization
is assumed.

Source: I. Z. Kiss, E. Kenah and G. A. Rempała, "Necessary and sufficient conditions for exact
closures of epidemic equations on configuration model networks", Journal of Mathematical Biology
(2023), Eqs. (4), (8)–(17), (24), Table 2, Theorem 2 and Lemma 1,
https://doi.org/10.1007/s00285-023-01967-9. The source's positive-coefficient family is extended
by its degree-at-most-one case. -/
theorem_wanted pairwiseClosure_exactness
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (size : ℕ → ℕ) (d : (j : ℕ) → Fin (size j) → ℕ)
    (G : (j : ℕ) → Ω → Matching (d j))
    (X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3)
    (β γ s₀ κ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hs₀ : 0 < s₀ ∧ s₀ < 1)
    (hκ : 0 ≤ κ) (hmean : 0 < ψ₁ ν 1)
    (hdegree : DegreeApproximation ν size d)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) β γ s₀)
    (hpgf :
      (0 < pgf id ν 0 ∧ 0 < ψ₁ ν 0 ∧ Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) ∨
      (∃ n : ℕ, 0 < n ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = u ^ n)) :
    (ExactClosure Ω P size d G X κ ↔ ∃ α : ℝ, 0 < α ∧ PoissonType ν α κ) ∧
    (∀ (n : ℕ) (p : unitInterval), 0 < n → 0 < (p : ℝ) → ν = binomial n p →
      (ExactClosure Ω P size d G X κ ↔ κ = ((n : ℝ) - 1) / n)) ∧
    (∀ n : ℕ, 0 < n → ν = Measure.dirac n →
      (ExactClosure Ω P size d G X κ ↔ κ = ((n : ℝ) - 1) / n)) ∧
    (∀ (rate : NNReal), 0 < rate → ν = poissonMeasure rate →
      (ExactClosure Ω P size d G X κ ↔ κ = 1)) ∧
    (∀ r p : ℝ, 0 < r → 0 < p → p < 1 →
      ν = negBinomialMeasure r (r * p / (1 - p)) →
      (ExactClosure Ω P size d G X κ ↔ κ = (r + 1) / r)) ∧
    (∀ p : unitInterval, 0 < (p : ℝ) → ν = binomial 1 p →
      ExactClosure Ω P size d G X 0) ∧
    (∀ j, (∀ v, d j v ≤ 1) → ∀ ω t A,
      triples (size j) (d j) (G j ω) (X j t ω) A 0 1 = 0 ∧
      closureTerm 0 (count 0 (X j t ω))
        (pairs (size j) (d j) (G j ω) (X j t ω) A 0)
        (pairs (size j) (d j) (G j ω) (X j t ω) 0 1) = 0) ∧
    (ExactClosure Ω P size d G X κ → EquivalentSystems ν κ β γ s₀)

end WantedExt.Biology.PairwiseClosureExactnessWanted
