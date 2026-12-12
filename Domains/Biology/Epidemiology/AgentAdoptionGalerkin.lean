/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Galerkin projection of an agent-based adoption model onto a metapopulation model

`n_a` agents move in a domain `𝕏` and carry statuses in `Fin n_s`. An agent in status `i` moves as
a diffusion whose generator is a linear operator `𝓛_i` on functions of the position, and changes
status `i → j` by first-order adoption at rate `γ_{ij}(x_α)` or by second-order adoption at rate
`∑_{β ≠ α} c_{ij} d_r(x_α, x_β) 1[s_β = j]`, with `d_r(x, y) = 1[dist x y ≤ r]`. The agent-based
operators act on functions `f(X, S)` of the positions `X = (x_α)` and statuses `S = (s_α)`:

* the motion operator `(𝓛 f)(X, S) = ∑_α (𝓛_{s_α} f(X[x_α := ·], S))(x_α)`;
* the adoption operator `(𝒢 f)(X, S) = ∑_α ∑_{i, j} (-r_{ij}^α(X, S) f(X, S) +
  1[s_α = j] r_{ij}^α(X, S[s_α := i]) f(X, S[s_α := i]))`, with `r_{ij}^α` the adoption rate of
  agent `α`.

A partition `𝕏 = A_1 ⊔ ⋯ ⊔ A_m` and a count matrix `N = (N_i^{(k)})` (the number of agents in `A_k`
with status `i`, with total `n_a`) define the indicator ansatz functions `Φ_N(X, S)` of the event
that exactly `N_i^{(k)}` agents lie in `A_k` with status `i`. With the inner product
`⟨f, g⟩ = (μ(𝕏) n_s)^{-n_a} ∑_S ∫ f g dX`, the Galerkin projection
`Q v = ∑_N ⟨Φ_N, v⟩ / ⟨Φ_N, 1⟩ Φ_N` of an operator `H` has the matrix representation
`Ĥ_{N M} = ⟨Φ_M, H Φ_N⟩ / ⟨Φ_N, 1⟩`, the rate of the transition from `N` to `M`.

## Main definitions

* `Counts`, `unitCount`, `total`, `states`: count matrices, the unit matrices `E_i^{(k)}`, the total
  number of agents of a count matrix and the set of count matrices of total `n_a`;
* `IsPartition`: a measurable partition of the domain into sets of positive measure;
* `AgentState`, `ansatz`, `pairing`: the state `(X, S)` of `n_a` agents, the functions `Φ_N` and the
  inner product;
* `motionOp`, `adoptionOp`, `firstOrderRate`, `secondOrderRate`: the agent-based operators and
  adoption rates;
* `migrationRate`, `firstOrderCoarse`, `contactProbability`: the coarse rates `λ_i^{(kl)}`,
  `γ_{ij}^{(k)}` and `b_{kl}`;
* `migrationMatrix`, `adoptionMatrix`: the matrices `L̂` and `Ĝ` of the statements, the latter of
  the propensities `firstOrderPropensity`, `withinPropensity` and `crossPropensity`;
* `masterRhs`: the right-hand side of the master equation of the metapopulation model.

## References

* S. Winkelmann, J. Zonker, C. Schütte and N. Djurdjevac Conrad, *Mathematical modeling of
  spatio-temporal population dynamics and application to epidemic spreading*, Mathematical
  Biosciences 336 (2021) 108619, doi:10.1016/j.mbs.2021.108619: Sections 2.1 and 2.2.
-/

@[expose] public section

open MeasureTheory Finset

namespace Domains.Biology.Epidemiology.AgentAdoptionGalerkin

variable {ns m : ℕ}

/-- **Count matrices** `N = (N_i^{(k)})`: the number of agents in status `i` in the region `k`. -/
abbrev Counts (ns m : ℕ) := Fin ns → Fin m → ℕ

/-- The total number of agents of a count matrix. -/
def total (N : Counts ns m) : ℕ := ∑ i, ∑ k, N i k

/-- **The unit count matrix** `E_i^{(k)}`: one at `(i, k)` and zero elsewhere. -/
def unitCount (i : Fin ns) (k : Fin m) : Counts ns m :=
  fun i' k' => if i' = i ∧ k' = k then 1 else 0

/-- **The count matrices of `n_a` agents**: the set `𝓜_{n_a}` of the matrices with total `n_a`. -/
def states (ns m na : ℕ) : Finset (Counts ns m) :=
  (Fintype.piFinset fun _ : Fin ns =>
    Fintype.piFinset fun _ : Fin m => Finset.range (na + 1)).filter fun N => total N = na

/-- **A measurable partition into sets of positive measure**: the sets `A_k` are measurable,
pairwise disjoint, cover `𝕏` and have positive measure. -/
structure IsPartition {𝕏 : Type*} [MeasurableSpace 𝕏] (μ : Measure 𝕏) (A : Fin m → Set 𝕏) :
    Prop where
  /-- The sets are measurable. -/
  measurableSet : ∀ k, MeasurableSet (A k)
  /-- The sets are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint A)
  /-- The sets cover `𝕏`. -/
  iUnion_eq : ⋃ k, A k = Set.univ
  /-- The sets have positive measure. -/
  measure_pos : ∀ k, 0 < μ (A k)

section Operators

variable {𝕏 : Type*} [MeasurableSpace 𝕏] {na : ℕ}

/-- The state `(X, S)` of `n_a` agents: positions and statuses. -/
abbrev AgentState (𝕏 : Type*) (na ns : ℕ) := (Fin na → 𝕏) × (Fin na → Fin ns)

open Classical in
/-- **The ansatz function `Φ_N(X, S)`**: `1` if exactly `N_i^{(k)}` agents lie in `A_k` with status
`i`, for every `i` and `k`, and `0` otherwise. -/
noncomputable def ansatz (A : Fin m → Set 𝕏) (N : Counts ns m) (y : AgentState 𝕏 na ns) : ℝ :=
  if ∀ i k, (Finset.univ.filter fun a : Fin na => y.1 a ∈ A k ∧ y.2 a = i).card = N i k
  then 1 else 0

/-- **The inner product** `⟨f, g⟩ = (μ(𝕏) n_s)^{-n_a} ∑_S ∫ f(X, S) g(X, S) dX` of functions of the
state of `n_a` agents. -/
noncomputable def pairing (μ : Measure 𝕏) (f g : AgentState 𝕏 na ns → ℝ) : ℝ :=
  (1 / (((μ Set.univ).toReal * ns) ^ na)) *
    ∑ S : Fin na → Fin ns, ∫ X, f (X, S) * g (X, S) ∂(Measure.pi fun _ : Fin na => μ)

/-- **The motion operator**: `(𝓛 f)(X, S) = ∑_α (𝓛_{s_α} f(X[x_α := ·], S))(x_α)`, where the
operator `𝓛_i` of the status `i` acts on the position of the agent `α` with the others fixed. -/
noncomputable def motionOp (𝓛 : Fin ns → (𝕏 → ℝ) →ₗ[ℝ] (𝕏 → ℝ)) (f : AgentState 𝕏 na ns → ℝ)
    (y : AgentState 𝕏 na ns) : ℝ :=
  ∑ a : Fin na, (𝓛 (y.2 a) fun x => f (Function.update y.1 a x, y.2)) (y.1 a)

/-- **The adoption operator** of the adoption rates `r_{ij}^α(X, S)`:
`(𝒢 f)(X, S) = ∑_α ∑_{i, j} (-r_{ij}^α(X, S) f(X, S) +
1[s_α = j] r_{ij}^α(X, S[s_α := i]) f(X, S[s_α := i]))`, the loss of the probability of the state
`(X, S)` by the adoptions `i → j` and the gain from the states in which agent `α` has status `i`
instead of `j`. -/
noncomputable def adoptionOp (r : Fin na → Fin ns → Fin ns → AgentState 𝕏 na ns → ℝ)
    (f : AgentState 𝕏 na ns → ℝ) (y : AgentState 𝕏 na ns) : ℝ :=
  ∑ a : Fin na, ∑ i, ∑ j,
    (-(r a i j y * f y) +
      if y.2 a = j then
        r a i j (y.1, Function.update y.2 a i) * f (y.1, Function.update y.2 a i) else 0)

/-- **The first-order adoption rates**: an agent `α` of status `i` adopts the status `j` at rate
`γ_{ij}(x_α)`. -/
def firstOrderRate (γ : Fin ns → Fin ns → 𝕏 → ℝ) (a : Fin na) (i j : Fin ns)
    (y : AgentState 𝕏 na ns) : ℝ :=
  if y.2 a = i then γ i j (y.1 a) else 0

open Classical in
/-- **The second-order adoption rates**: an agent `α` of status `i` adopts the status `j` at rate
`∑_{β ≠ α} c_{ij} d_r(x_α, x_β) 1[s_β = j]`, with `d_r(x, y) = 1[dist x y ≤ r]`. -/
noncomputable def secondOrderRate [PseudoMetricSpace 𝕏] (c : Fin ns → Fin ns → ℝ) (r : ℝ)
    (a : Fin na) (i j : Fin ns) (y : AgentState 𝕏 na ns) : ℝ :=
  if y.2 a = i then
    ∑ b ∈ Finset.univ.erase a,
      c i j * (if dist (y.1 a) (y.1 b) ≤ r then 1 else 0) * (if y.2 b = j then 1 else 0)
  else 0

/-- **The coarse migration rate** `λ_i^{(kl)} = ⟨1_{A_l}, 𝓛_i 1_{A_k}⟩ / ⟨1_{A_k}, 1⟩`. -/
noncomputable def migrationRate (μ : Measure 𝕏) (𝓛 : Fin ns → (𝕏 → ℝ) →ₗ[ℝ] (𝕏 → ℝ))
    (A : Fin m → Set 𝕏) (i : Fin ns) (k l : Fin m) : ℝ :=
  (∫ x, (A l).indicator (fun _ => (1 : ℝ)) x *
    (𝓛 i ((A k).indicator fun _ => (1 : ℝ))) x ∂μ) / (μ (A k)).toReal

/-- **The coarse first-order adoption rate** `γ_{ij}^{(k)} = ∫_{A_k} γ_{ij} / |A_k|`. -/
noncomputable def firstOrderCoarse (μ : Measure 𝕏) (γ : Fin ns → Fin ns → 𝕏 → ℝ)
    (A : Fin m → Set 𝕏) (i j : Fin ns) (k : Fin m) : ℝ :=
  (∫ x in A k, γ i j x ∂μ) / (μ (A k)).toReal

/-- **The contact probability** `b_{kl}`: the probability that two agents, independent and uniform
in `A_k` and `A_l`, are at distance at most `r` (a probability when `A_k` and `A_l` have positive
finite measure). -/
noncomputable def contactProbability [PseudoMetricSpace 𝕏] (μ : Measure 𝕏) (r : ℝ)
    (A : Fin m → Set 𝕏) (k l : Fin m) : ℝ :=
  ((μ.prod μ) {p | p.1 ∈ A k ∧ p.2 ∈ A l ∧ dist p.1 p.2 ≤ r}).toReal /
    ((μ (A k)).toReal * (μ (A l)).toReal)

end Operators

section Matrices

/-- **The matrix `L̂` of the projected motion operator** from the coarse rates `λ_i^{(kl)}`:
`L̂_{N M} = λ_i^{(kl)} N_i^{(k)}` if `M = N + E_i^{(l)} - E_i^{(k)}` with `k ≠ l`, the diagonal
entry is `L̂_{N N} = -∑_i ∑_k ∑_{l ≠ k} λ_i^{(kl)} N_i^{(k)}` and the other entries vanish. The rows
sum to zero. -/
noncomputable def migrationMatrix (lam : Fin ns → Fin m → Fin m → ℝ) (N M : Counts ns m) : ℝ :=
  (∑ i, ∑ k, ∑ l, if k ≠ l ∧ M + unitCount i k = N + unitCount i l then lam i k l * N i k else 0) -
    if M = N then ∑ i, ∑ k, ∑ l, if k ≠ l then lam i k l * N i k else 0 else 0

/-- **The matrix `Ĝ` of a projected adoption operator** from the propensities `f_{ij}^{(k)}(N)` of
the adoption `i → j` in the region `k`: `Ĝ_{N M} = f_{ij}^{(k)}(N)` if
`M = N - E_i^{(k)} + E_j^{(k)}` with `i ≠ j`, the diagonal entry is
`Ĝ_{N N} = -∑_k ∑_{i ≠ j} f_{ij}^{(k)}(N)` and the other entries vanish. The row of `N` sums to
zero when `f_{ij}^{(k)}(N) = 0` whenever `N_i^{(k)} = 0` (no agent can adopt), as for the three
propensities below. -/
noncomputable def adoptionMatrix (f : Fin ns → Fin ns → Fin m → Counts ns m → ℝ)
    (N M : Counts ns m) : ℝ :=
  (∑ i, ∑ j, ∑ k, if i ≠ j ∧ M + unitCount i k = N + unitCount j k then f i j k N else 0) -
    if M = N then ∑ i, ∑ j, ∑ k, if i ≠ j then f i j k N else 0 else 0

/-- **The first-order propensity** `f̂_{ij}^{(k)}(N) = γ_{ij}^{(k)} N_i^{(k)}`. -/
def firstOrderPropensity (γ : Fin ns → Fin ns → Fin m → ℝ) (i j : Fin ns) (k : Fin m)
    (N : Counts ns m) : ℝ :=
  γ i j k * N i k

/-- **The within-region second-order propensity**
`f̂_{ij}^{(k)}(N) = c_{ij} b_{kk} N_i^{(k)} N_j^{(k)}` of the metapopulation model. -/
def withinPropensity (c : Fin ns → Fin ns → ℝ) (b : Fin m → Fin m → ℝ) (i j : Fin ns)
    (k : Fin m) (N : Counts ns m) : ℝ :=
  c i j * b k k * N i k * N j k

/-- **The cross-region second-order propensity**
`ε_{ij}^{(k)}(N) = c_{ij} ∑_{l ≠ k} b_{kl} N_i^{(k)} N_j^{(l)}`. -/
def crossPropensity (c : Fin ns → Fin ns → ℝ) (b : Fin m → Fin m → ℝ) (i j : Fin ns)
    (k : Fin m) (N : Counts ns m) : ℝ :=
  c i j * ∑ l ∈ Finset.univ.erase k, b k l * N i k * N j l

/-- **The right-hand side of the master equation** of the stochastic metapopulation model for
`P(N, t)`, with migration rates `λ_i^{(kl)}` and within-region propensities `f̂_{ij}^{(k)}`:
`∑_{k ≠ l} ∑_i λ_i^{(kl)} [(N_i^{(k)} + 1) P(N + E_i^{(k)} - E_i^{(l)}) - N_i^{(k)} P(N)] +
∑_k ∑_{i ≠ j} [f̂_{ij}^{(k)}(N') P(N') - f̂_{ij}^{(k)}(N) P(N)]` with
`N' = N + E_i^{(k)} - E_j^{(k)}`.
The subtractions are truncated, which only produces count matrices of total larger than `n_a`:
`P` is meant to vanish on them, as `masterRhs_eq_sum` assumes. -/
noncomputable def masterRhs (lam : Fin ns → Fin m → Fin m → ℝ)
    (f : Fin ns → Fin ns → Fin m → Counts ns m → ℝ) (P : Counts ns m → ℝ) (N : Counts ns m) :
    ℝ :=
  (∑ k, ∑ l, ∑ i, if k ≠ l then
      lam i k l * (((N i k + 1 : ℕ) : ℝ) * P (N + unitCount i k - unitCount i l) -
        (N i k : ℝ) * P N) else 0) +
    ∑ k, ∑ i, ∑ j, if i ≠ j then
      (f i j k (N + unitCount i k - unitCount j k) * P (N + unitCount i k - unitCount j k) -
        f i j k N * P N) else 0

end Matrices

end Domains.Biology.Epidemiology.AgentAdoptionGalerkin
