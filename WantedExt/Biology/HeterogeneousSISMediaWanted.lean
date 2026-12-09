/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Heterogeneous mean-field SIS threshold with media coverage -/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSISMediaWanted

open Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- Infection fractions indexed by degree, together with media coverage. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × ℝ

/-- Degree index `k` represents the positive degree `k.val + 1`. -/
def degree {n : ℕ} (k : Fin n) : ℝ := (k.val + 1 : ℕ)

/-- Parameters of the heterogeneous mean-field SIS model with media coverage: the degree
distribution `p` (`p k` for degree index `k`), the transmission rate `beta` (β), the recovery
rate `mu` (μ), the media saturation constant `a`, the media growth rate `omega` (ω), the media
decay rate `lambda` (λ), the baseline media coverage `m0` (m₀) and the node count `N`. -/
structure Params (n : ℕ) where
  p : Fin n → ℝ
  beta : ℝ
  mu : ℝ
  a : ℝ
  omega : ℝ
  lambda : ℝ
  m0 : ℝ
  N : ℕ

/-- Mean degree of the network. -/
def Params.meanDegree {n : ℕ} (P : Params n) : ℝ :=
  ∑ k, degree k * P.p k

/-- Second moment of the degree distribution. -/
def Params.secondMoment {n : ℕ} (P : Params n) : ℝ :=
  ∑ k, degree k ^ 2 * P.p k

/-- Probability that a random edge points to an infected node on an uncorrelated network. -/
noncomputable def Params.theta {n : ℕ} (P : Params n) (i : Fin n → ℝ) : ℝ :=
  (∑ k, degree k * P.p k * i k) / P.meanDegree

/-- Saturating media response `P(M, k) = kM / (a + kM)`. -/
noncomputable def Params.mediaResponse {n : ℕ} (P : Params n) (M : ℝ) (k : Fin n) : ℝ :=
  degree k * M / (P.a + degree k * M)

/-- The infection and media equations of Wang et al. (2013), model (1)–(2), at a state `(i, M)`:
the infection component at degree index `k` is `β (1 - P(M, k)) d_k (1 - i_k) Θ(i) - μ i_k`,
and the media component is `m₀ + ω N ∑ₖ p_k i_k - λ M`, where `d_k = degree k`, `P` is
`mediaResponse` and `Θ` is `theta`. -/
noncomputable def Params.field {n : ℕ} (P : Params n) (x : State n) : State n :=
  (fun k => P.beta * (1 - P.mediaResponse x.2 k) * degree k * (1 - x.1 k) *
      P.theta x.1 - P.mu * x.1 k,
    P.m0 + P.omega * P.N * (∑ k, P.p k * x.1 k) - P.lambda * x.2)

/-- Physical states have infection fractions in `[0, 1]` and nonnegative media coverage. -/
def physicalDomain (n : ℕ) : Set (State n) :=
  {x | (∀ k, x.1 k ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ x.2}

/-- The states with `0 ≤ i_k ≤ 1` for every degree index `k` and
`m₀ / λ ≤ M ≤ (m₀ + ω N) / λ`. -/
def Params.box {n : ℕ} (P : Params n) : Set (State n) :=
  {x | (∀ k, x.1 k ∈ Set.Icc (0 : ℝ) 1) ∧
    x.2 ∈ Set.Icc (P.m0 / P.lambda) ((P.m0 + P.omega * P.N) / P.lambda)}

/-- The disease-free state `E₀ = (0, …, 0, m₀ / λ)`. -/
noncomputable def Params.diseaseFree {n : ℕ} (P : Params n) : State n :=
  (0, P.m0 / P.lambda)

/-- The matrix with entries `F_kj = a β λ d_k d_j p_j / ((a λ + d_k m₀) ⟨k⟩)`, where
`d_k = degree k` and `⟨k⟩` is `meanDegree`. -/
noncomputable def Params.infectionMatrix {n : ℕ} (P : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => P.a * P.beta * P.lambda * degree k * degree j * P.p j /
    ((P.a * P.lambda + degree k * P.m0) * P.meanDegree)

/-- The prerequisite next-generation reproduction number specialized to `F` and `V = μI`. -/
noncomputable def Params.reproductionNumber {n : ℕ} (P : Params n) : ℝ :=
  R0 P.infectionMatrix (P.mu • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Lyapunov stability relative to initial states in a specified physical domain. -/
def IsLyapunovStableOn {n : ℕ} (f : State n → State n) (s : Set (State n))
    (xs : State n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State n, IsForwardSolution f x → x 0 ∈ s →
    ‖x 0 - xs‖ < δ → ∀ t, 0 ≤ t → ‖x t - xs‖ < ε

/-- **Heterogeneous mean-field SIS threshold with media coverage.** Degrees are `1, …, n`,
with `n > 0`, nonnegative normalized degree probabilities, and a positive node count. The
parameters `β, μ, a, ω, λ` are positive and the baseline `m₀` is nonnegative.

Every physical initial state has a global forward solution, physical states remain physical,
and distance to the infection/media box tends to zero, including when initial media coverage
is below `m₀ / λ`. The disease-free equilibrium `E₀` is unique among physical equilibria with
all infected fractions zero. The next-generation reproduction number is
`R₀ = aβλ / (μ⟨k⟩) ∑ₖ k²p(k) / (aλ + km₀)`.

Relative to the physical domain, `R₀ < 1` gives Lyapunov stability and global attraction,
hence local and global asymptotic stability; `R₀ > 1` gives instability. No assertion is made
at `R₀ = 1`. If `m₀ = 0`, `R₀ = β⟨k²⟩ / (μ⟨k⟩)` and changing `ω > 0` leaves it unchanged.
For `m₀ > 0`, `R₀ < aβλ / (μm₀)`; in particular `β ≤ μm₀ / (aλ)` is subcritical. This bound
is uniform in `n` and the degree distribution, so it also applies along finite degree-cutoff
families whose second moments diverge. The reproduction number is strictly decreasing in
nonnegative baseline coverage.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392(23) (2013), 5824–5835, §2, model (1)–(2), and
§3.1, Remark 1 and Theorems 1–2, https://doi.org/10.1016/j.physa.2013.07.067.
The uniform positive-baseline bound and its threshold consequence are algebraic refinements
of the displayed reproduction-number formula. -/
theorem_wanted threshold (n : ℕ) (hn : 0 < n) (P : Params n)
    (hp : ∀ k, 0 ≤ P.p k) (hsum : ∑ k, P.p k = 1) (hN : 0 < P.N)
    (hbeta : 0 < P.beta) (hmu : 0 < P.mu) (ha : 0 < P.a)
    (homega : 0 < P.omega) (hlambda : 0 < P.lambda) (hm0 : 0 ≤ P.m0) :
    (∀ x₀ ∈ physicalDomain n, ∃ x : ℝ → State n,
      IsForwardSolution P.field x ∧ x 0 = x₀) ∧
    (∀ x : ℝ → State n, IsForwardSolution P.field x → x 0 ∈ physicalDomain n →
      (∀ t, 0 ≤ t → x t ∈ physicalDomain n) ∧
      Tendsto (fun t => Metric.infDist (x t) P.box) atTop (𝓝 0)) ∧
    P.diseaseFree ∈ physicalDomain n ∧ P.field P.diseaseFree = 0 ∧
    (∀ z ∈ physicalDomain n, P.field z = 0 → z.1 = 0 → z = P.diseaseFree) ∧
    P.reproductionNumber = P.a * P.beta * P.lambda / (P.mu * P.meanDegree) *
      (∑ k, degree k ^ 2 * P.p k / (P.a * P.lambda + degree k * P.m0)) ∧
    (P.reproductionNumber < 1 →
      IsLyapunovStableOn P.field (physicalDomain n) P.diseaseFree ∧
      ∀ x : ℝ → State n, IsForwardSolution P.field x → x 0 ∈ physicalDomain n →
        Tendsto x atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.reproductionNumber →
      ¬ IsLyapunovStableOn P.field (physicalDomain n) P.diseaseFree) ∧
    (P.m0 = 0 →
      P.reproductionNumber = P.beta * P.secondMoment / (P.mu * P.meanDegree) ∧
      ∀ w : ℝ, 0 < w → ({P with omega := w}).reproductionNumber = P.reproductionNumber) ∧
    (0 < P.m0 →
      P.reproductionNumber < P.a * P.beta * P.lambda / (P.mu * P.m0) ∧
      (P.beta ≤ P.mu * P.m0 / (P.a * P.lambda) → P.reproductionNumber < 1)) ∧
    StrictAntiOn (fun b : ℝ => ({P with m0 := b}).reproductionNumber) (Set.Ici 0)

end WantedExt.Biology.HeterogeneousSISMediaWanted
