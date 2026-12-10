/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The SIR epidemic on a configuration-model random graph

Half-edges and perfect matchings of a degree sequence, the multiplicity matrix of a matching,
the rate matrix of the SIR epidemic on a fixed multigraph, the vertex and half-edge counts, the
epidemic probabilities on the random multigraph and the random simple graph, the degree
conditions (D1)–(D6) and (G1), the limit functions and the reproduction number.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

/-! ### The random graphs -/

/-- The half-edges of the degree sequence `d`: vertex `i` carries `d i` of them. -/
abbrev HalfEdge {n : ℕ} (d : Fin n → ℕ) : Type := Σ i : Fin n, Fin (d i)

/-- The perfect matchings of the half-edges: fixed-point-free involutions. -/
abbrev Matching {n : ℕ} (d : Fin n → ℕ) : Type :=
  {σ : Equiv.Perm (HalfEdge d) // ∀ h, σ h ≠ h ∧ σ (σ h) = h}

/-- The multiplicity matrix of the multigraph of a matching: `mult σ i j` is the number of
half-edges at `i` matched to a half-edge at `j` (the number of edges between `i ≠ j`). -/
def mult {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (i j : Fin n) : ℕ :=
  (univ.filter fun h : HalfEdge d => h.1 = i ∧ (σ.1 h).1 = j).card

/-- The multigraph of a matching is simple: no loops and no multiple edges. -/
def IsSimple {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) : Prop :=
  (∀ i, mult σ i i = 0) ∧ ∀ i j, mult σ i j ≤ 1

/-! ### The epidemic on a fixed multigraph -/

/-- The total rate of a single transition `x → y` of the SIR epidemic on the multigraph with
multiplicities `M`: a susceptible vertex `i` becomes infective at rate `β ∑_j M i j` over the
infective vertices `j`, and an infective vertex recovers at rate `ρ`. -/
noncomputable def jumpRate {n : ℕ} (M : Fin n → Fin n → ℕ) (β ρ : ℝ) (x y : Fin n → Fin 3) :
    ℝ :=
  ∑ i, ((if x i = 0 ∧ y = Function.update x i 1 then
      β * ∑ j, (if x j = 1 then (M i j : ℝ) else 0) else 0) +
    (if x i = 1 ∧ y = Function.update x i 2 then ρ else 0))

/-- The rate matrix of the SIR epidemic on the multigraph `M`: off the diagonal the
single-transition rates, and on the diagonal minus the total rate out of the state. It is a
rate matrix (`IsRateMatrix`) whenever `β, ρ ≥ 0`. -/
noncomputable def sirRateMatrix {n : ℕ} (M : Fin n → Fin n → ℕ) (β ρ : ℝ) :
    Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℝ :=
  fun x y => if y = x then -∑ z ∈ univ.erase x, jumpRate M β ρ x z else jumpRate M β ρ x y

/-- The number of vertices in state `c` (`0` susceptible, `1` infective, `2` recovered). -/
def count {n : ℕ} (c : Fin 3) (x : Fin n → Fin 3) : ℕ :=
  (univ.filter fun i => x i = c).card

/-- The number `X_S` of susceptible half-edges: the total degree of the susceptible vertices. -/
def susceptibleHalfEdges {n : ℕ} (d : Fin n → ℕ) (x : Fin n → Fin 3) : ℕ :=
  ∑ i ∈ univ.filter (fun i => x i = 0), d i

open Classical in
/-- The probability that the epidemic path started from `x₀` lies in `E`, for the random graph
of the degree sequence `d`: the configuration multigraph `G*` (`simple = false`, a uniform
matching) or the uniform simple graph `G` (`simple = true`, a uniform matching conditioned on a
simple multigraph). When no matching qualifies (an odd total degree, or `simple = true` and no
matching gives a simple multigraph), the denominator is `0` and Lean's `x / 0 = 0` convention
makes the value `0` for every `E`. (`hQ` records that each epidemic rate matrix is a rate
matrix.) -/
noncomputable def epidemicProb {n : ℕ} (d : Fin n → ℕ) (simple : Bool) (β ρ : ℝ)
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (E : (ℝ≥0 → Fin n → Fin 3) → Prop) : ℝ :=
  (∑ σ : Matching d, if simple → IsSimple σ then
      (ctmcInputMeasure (hQ σ)).real
        {ω | E fun t => ctmcPath (sirRateMatrix (mult σ) β ρ) x₀ ω t} else 0) /
    ((univ.filter fun σ : Matching d => simple → IsSimple σ).card : ℝ)

/-! ### The degree conditions and the limit functions -/

/-- The number of initially susceptible vertices of degree `k`. -/
def numSDeg {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (k : ℕ) : ℕ :=
  (univ.filter fun i => x₀ i = 0 ∧ d i = k).card

/-- The total degree of the initial vertices in state `c`. -/
def degreeSum {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (c : Fin 3) : ℕ :=
  ∑ i ∈ univ.filter (fun i => x₀ i = c), d i

/-- The largest degree of an initially infective vertex (`0` if there is none). -/
def maxInfectiveDegree {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) : ℕ :=
  (univ.filter fun i => x₀ i = 1).sup d

/-- The degree conditions (D1)–(D6) of Janson, Luczak and Windridge (2014) for a sequence of
degree sequences `d n` and initial states `x₀ n` on `n` vertices, with limits `α_S, α_I, α_R`,
degree law `p` of mean `λ`, and degree-sum limits `μ, μ_S, μ_I, μ_R`; also the total degree is
even, as a perfect matching of the half-edges requires. -/
structure Conditions (d : (n : ℕ) → Fin n → ℕ) (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ)
    (αS αI αR lam μ μS μI μR ρ : ℝ) : Prop where
  /-- Each total degree is even. -/
  even : ∀ n, Even (∑ i, d n i)
  /-- (D1) The fractions of initially susceptible, infective and recovered vertices converge,
  the first to a positive limit. -/
  αS_pos : 0 < αS
  d1S : Tendsto (fun n : ℕ => (count 0 (x₀ n) : ℝ) / n) atTop (𝓝 αS)
  d1I : Tendsto (fun n : ℕ => (count 1 (x₀ n) : ℝ) / n) atTop (𝓝 αI)
  d1R : Tendsto (fun n : ℕ => (count 2 (x₀ n) : ℝ) / n) atTop (𝓝 αR)
  /-- (D2) The degree distribution of the susceptibles converges to the probability law `p`,
  of mean `λ ∈ (0, ∞)`. -/
  p_nonneg : ∀ k, 0 ≤ p k
  hasSum_p : HasSum p 1
  hasSum_mean : HasSum (fun k : ℕ => (k : ℝ) * p k) lam
  lam_pos : 0 < lam
  d2 : ∀ k, Tendsto (fun n : ℕ => (numSDeg (d n) (x₀ n) k : ℝ) / count 0 (x₀ n)) atTop
    (𝓝 (p k))
  /-- (D3) The mean degree of the susceptibles converges to `λ`. -/
  d3 : Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 0 : ℝ) / count 0 (x₀ n)) atTop (𝓝 lam)
  /-- (D4) The degree sums, divided by `n`, converge. -/
  μ_pos : 0 < μ
  d4 : Tendsto (fun n : ℕ => (∑ i, d n i : ℝ) / n) atTop (𝓝 μ)
  d4S : Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 0 : ℝ) / n) atTop (𝓝 μS)
  d4I : Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 1 : ℝ) / n) atTop (𝓝 μI)
  d4R : Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 2 : ℝ) / n) atTop (𝓝 μR)
  /-- (D5) The largest degree of an initial infective is `o(n)`. -/
  d5 : Tendsto (fun n : ℕ => (maxInfectiveDegree (d n) (x₀ n) : ℝ) / n) atTop (𝓝 0)
  /-- (D6) `p_1 > 0`, or `ρ > 0`, or `μ_R > 0`. -/
  d6 : 0 < p 1 ∨ 0 < ρ ∨ 0 < μR

/-- The condition (G1): `∑ d_i² = O(n)`. -/
def SquareSumBound (d : (n : ℕ) → Fin n → ℕ) : Prop :=
  ∃ C : ℝ, ∀ n, (∑ i, (d n i : ℝ) ^ 2) ≤ C * n

/-- `v_S(θ) = α_S ∑_k p_k θ^k` (Eq. (2.11)). -/
noncomputable def vS (αS : ℝ) (p : ℕ → ℝ) (θ : ℝ) : ℝ := αS * ∑' k, p k * θ ^ k

/-- `h_S(θ) = θ v_S'(θ) = α_S ∑_k k p_k θ^k` (Eq. (2.12)). -/
noncomputable def hS (αS : ℝ) (p : ℕ → ℝ) (θ : ℝ) : ℝ := αS * ∑' k : ℕ, (k : ℝ) * p k * θ ^ k

/-- `h_I(θ) = μ θ² - h_S(θ) - μ_R θ - (μ ρ / β) θ (1 - θ)` (Eqs. (2.13)–(2.15)). -/
noncomputable def hI (αS μ μR β ρ : ℝ) (p : ℕ → ℝ) (θ : ℝ) : ℝ :=
  μ * θ ^ 2 - hS αS p θ - (μR * θ + μ * ρ / β * θ * (1 - θ))

/-- The infective pressure `p_I(θ) = h_I(θ) / (μ θ²)` (Eq. (2.18)). -/
noncomputable def pI (αS μ μR β ρ : ℝ) (p : ℕ → ℝ) (θ : ℝ) : ℝ :=
  hI αS μ μR β ρ p θ / (μ * θ ^ 2)

/-- `θ` solves `θ' = -β θ p_I(θ)` on `[0, ∞)` with `θ_0 = 1` (Eq. (2.19)). -/
def IsThetaSolution (αS μ μR β ρ : ℝ) (p : ℕ → ℝ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = 1 ∧ ∀ t, 0 ≤ t →
    HasDerivWithinAt θ (-β * θ t * pI αS μ μR β ρ p (θ t)) (Set.Ici 0) t

/-- The solution `Î_t = e^{-ρ t} α_I + ∫_0^t e^{-ρ (t - s)} β h_I(θ_s) h_S(θ_s) / h_X(θ_s) ds`
of `Î' = β h_I h_S / h_X - ρ Î`, `Î_0 = α_I` (Eq. (2.20)). -/
noncomputable def infectiveLimit (αS αI μ μR β ρ : ℝ) (p : ℕ → ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ρ * t) * αI + ∫ s in (0 : ℝ)..t, Real.exp (-ρ * (t - s)) *
    (β * hI αS μ μR β ρ p (θ s) * hS αS p (θ s) / (μ * θ s ^ 2))

/-- `R₀ = (β / (ρ + β)) (α_S / μ) ∑_k (k - 1) k p_k` (Eq. (2.23)), with values in `[0, ∞]`:
the terms `(k - 1) k p_k` are nonnegative for a degree law `p ≥ 0`, so the sum is `∞` exactly when
`(p_k)` has no second moment, and then `R₀ = ∞` (Janson, Luczak and Windridge 2014, end of
Section 7); when the second moment is finite, `R₀` is the real number of Eq. (2.23). Both claims
about `R₀` assume that the prefactor `β / (ρ + β) · (α_S / μ)` is positive, as it is when `β > 0`,
`ρ ≥ 0`, `α_S > 0` and `μ > 0`; otherwise `ENNReal.ofReal` sends it to `0`, and `R₀ = 0` for
every `p`, since `0 · ∞ = 0` in `ℝ≥0∞`. -/
noncomputable def R0 (αS μ β ρ : ℝ) (p : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (β / (ρ + β) * (αS / μ)) * ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) * k * p k)

/-- The number `S_∞` of vertices that are still susceptible at the end of the epidemic (the
counts of susceptibles never increase). -/
noncomputable def finalSusceptible {n : ℕ} (path : ℝ≥0 → Fin n → Fin 3) : ℕ :=
  ⨅ t, count 0 (path t)

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
