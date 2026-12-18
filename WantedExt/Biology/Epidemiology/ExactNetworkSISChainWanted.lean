/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The exact discrete-time SIS chain on a network and its mean-field map

Let `G` be a finite simple graph with vertex set `V` of size `n`, adjacency matrix `A` and
neighbourhoods `N_i = {j | G.Adj i j}`. The exact discrete-time SIS model of Ahn and Hassibi is
the Markov chain on the `2ⁿ` states `X ⊆ V`, a state being the set of infected nodes. Given the
state `X`, the nodes update independently; a node `i` with `m_i = |N_i ∩ X|` infected neighbours
is healthy at the next step with probability `(1 - β)^{m_i}` if it is healthy, and
`δ (1 - β)^{m_i}` if it is infected (it recovers and is not reinfected). Its transition matrix is
`transitionMatrix`, the probability that node `i` is infected at time `t` is `marginal`, and the
probability that some node is infected at time `t` is `survivalProb`. Replacing the neighbours'
indicators by their marginal probabilities gives the mean-field map `meanFieldMap`,
`Φ_i(x) = (1 - δ) x_i + (1 - (1 - δ) x_i) (1 - ∏_{j ∈ N_i} (1 - β x_j))`.

The theorem `exact_sis_chain_and_mean_field_fixed_point` states, for a connected graph, the linear
upper bound on the exact marginals, the bound of the chain's survival probability by the iterates
of `Φ` from the all-ones vector, the logarithmic mixing time of the chain when
`β λ_max(A) / δ < 1`, and, when `β λ_max(A) / δ > 1`, the unique nonzero fixed point of `Φ`
in `[0, 1]ⁿ` that attracts every nonzero initial vector, together with the same statement for the
continuous-time mean-field system, the network Levins system of
`Domains.Biology.Ecology.LevinsNetwork` with colonization matrix `β A` and recovery rates `δ`.
That last part is the special case `C = β • A`, `e = fun _ => δ` of the wanted Lajmanovich–Yorke
theorem `MultigroupSISThresholdWanted.exists_endemic_of_one_lt_persistenceNumber` of
`WantedExt.Biology.Epidemiology.MultigroupSISThresholdWanted`.

## Sources

* N. Azizan Ruhi, H. J. Ahn and B. Hassibi, "Analysis of Exact and Approximated Epidemic Models
  over Complex Networks", arXiv:1609.09565v1 (2016), https://doi.org/10.48550/arXiv.1609.09565,
  Section 2: Eqs. (2.1)–(2.2) and (2.6), Lemma 2.2, Theorems 2.3, 2.4 and 2.6 (with its proof,
  Eqs. (A.30)–(A.42)), Propositions 2.5 and 2.10.
* H. J. Ahn and B. Hassibi, "Global dynamics of epidemic spread over complex networks", 52nd IEEE
  Conference on Decision and Control (2013), 4579–4585, https://doi.org/10.1109/CDC.2013.6760600.
* H. J. Ahn and B. Hassibi, "On the mixing time of the SIS Markov chain model for epidemic
  spread", 53rd IEEE Conference on Decision and Control (2014), 6221–6227,
  https://doi.org/10.1109/CDC.2014.7040364.
* A. Lajmanovich and J. A. Yorke, "A deterministic model for gonorrhea in a nonhomogeneous
  population", Math. Biosci. 28 (1976), 221–236, for the continuous-time mean-field system.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ExactNetworkSISChainWanted

open Filter Topology Matrix Finset MathlibExt.Biology.Ecology

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Probability of being healthy at the next step in the exact SIS chain.** Given the set `X`
of infected nodes, node `i` has `m_i = |N_i ∩ X|` infected neighbours; it is healthy at the next
step with probability `(1 - β)^{m_i}` if `i ∉ X` (none of its infected neighbours infects it, each
independently with probability `β`), and with probability `δ (1 - β)^{m_i}` if `i ∈ X` (it
recovers with probability `δ` and is not reinfected).

Source: N. Azizan Ruhi, H. J. Ahn and B. Hassibi, arXiv:1609.09565v1 (2016), Section 2.1.1,
Eq. (2.2). -/
noncomputable def healthyProb (β δ : ℝ) (X : Finset V) (i : V) : ℝ :=
  if i ∈ X then δ * (1 - β) ^ #{j ∈ X | G.Adj i j} else (1 - β) ^ #{j ∈ X | G.Adj i j}

/-- **Transition matrix of the exact SIS chain.** The states are the sets `X ⊆ V` of infected
nodes, and given the state `X` the nodes update independently, so the probability of moving from
`X` to `Y` is `S_{X,Y} = ∏_i P(ξ_i(t + 1) = Y_i | ξ(t) = X)`: the factor of node `i` is
`healthyProb G β δ X i` if `i ∉ Y` and `1 - healthyProb G β δ X i` if `i ∈ Y`.

Source: N. Azizan Ruhi, H. J. Ahn and B. Hassibi, arXiv:1609.09565v1 (2016), Section 2.1.1,
Eqs. (2.1)–(2.2). -/
noncomputable def transitionMatrix (β δ : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun X Y =>
    ∏ i, if i ∈ Y then 1 - healthyProb G β δ X i else healthyProb G β δ X i

/-- **Exact marginal infection probability.** For the exact SIS chain started from the law `μ`
on the sets of infected nodes, the law at time `t` is the row vector `μ Sᵗ`, and the probability
that node `i` is infected at time `t` is `p_i(t) = ∑_{Y ∋ i} (μ Sᵗ)_Y`.

Source: N. Azizan Ruhi, H. J. Ahn and B. Hassibi, arXiv:1609.09565v1 (2016), Sections 2.1.1
and 2.3.1. -/
noncomputable def marginal (β δ : ℝ) (μ : Finset V → ℝ) (t : ℕ) (i : V) : ℝ :=
  ∑ Y with i ∈ Y, (μ ᵥ* (transitionMatrix G β δ ^ t)) Y

/-- **Survival probability of the exact SIS chain.** The probability that some node is infected
at time `t` when the set of infected nodes at time `0` is `X`,
`P(ξ(t) ≠ 0 | ξ(0) = X) = ∑_{Y ≠ ∅} (Sᵗ)_{X,Y}`.

Source: N. Azizan Ruhi, H. J. Ahn and B. Hassibi, arXiv:1609.09565v1 (2016), Section 2.3.2,
Eq. (2.25). -/
noncomputable def survivalProb (β δ : ℝ) (X : Finset V) (t : ℕ) : ℝ :=
  ∑ Y with Y ≠ ∅, (transitionMatrix G β δ ^ t) X Y

/-- **Mean-field map of the SIS chain.** Replacing the neighbours' infection indicators by their
marginal probabilities `x_j` gives the map
`Φ_i(x) = (1 - δ) x_i + (1 - (1 - δ) x_i) (1 - ∏_{j ∈ N_i} (1 - β x_j))`. The formula is defined
for all real `x`; the probability reading is for `x ∈ [0, 1]ⁿ`.

Source: N. Azizan Ruhi, H. J. Ahn and B. Hassibi, arXiv:1609.09565v1 (2016), Section 2.1.2,
Eq. (2.6). -/
noncomputable def meanFieldMap (β δ : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i => (1 - δ) * x i + (1 - (1 - δ) * x i) * (1 - ∏ j with G.Adj i j, (1 - β * x j))

/-- **Exact discrete-time network SIS chain and its mean-field fixed point.** Let `G` be a
connected finite simple graph on `n` nodes with adjacency matrix `A`, let `β, δ ∈ [0, 1]`, let
`S = transitionMatrix G β δ` and `Φ = meanFieldMap G β δ`, and write `λ_max(M)` for the largest
real eigenvalue `sSup (spectrum ℝ M)` of a real symmetric matrix `M` (for a Hermitian matrix on a
nonempty index type, this is `Matrix.IsHermitian.lambdaMax`). Then:

* (Stationary law.) If `δ > 0` and `β < 1`, a probability vector `μ` on the states satisfies
  `μ S = μ` exactly when it is the point mass at the all-healthy state `∅`.
* (Linear upper bound, item 1.) For every initial law `μ`, every time `t` and every node `i`, the
  exact marginals satisfy `p_i(t + 1) ≤ (1 - δ) p_i(t) + β ∑_{j ∈ N_i} p_j(t)`.
* (Survival bound, item 1.) For every initial state `X` and every time `t`,
  `P(ξ(t) ≠ 0 | ξ(0) = X) ≤ 1 - ∏_{i ∈ X} (1 - Φᵗ_i(𝟙))`, where `𝟙` is the all-ones vector.
* (Fast extinction, item 2.) If `δ > 0` and `β λ_max(A) / δ < 1`, then for every `ε > 0` and
  every time `t` with `log (n / ε) ≤ t log (1 / λ_max((1 - δ) I + β A))`, every initial state has
  `P(ξ(t) ≠ 0 | ξ(0) = X) ≤ ε`.
* (Threshold, item 3.) If `δ > 0`, then `β λ_max(A) / δ > 1` exactly when
  `λ_max((1 - δ) I + β A) > 1`.
* (Endemic fixed point, item 3.) If `0 < δ < 1` and `β λ_max(A) / δ > 1`, then `Φ` has a unique
  fixed point `x* ≠ 0` in `[0, 1]ⁿ`, and `Φᵗ(p) → x*` for every `p ∈ [0, 1]ⁿ` with `p ≠ 0`.
* (Continuous time, item 3.) If `δ > 0` and `β λ_max(A) / δ > 1`, the continuous-time mean-field
  system `y_i' = β (1 - y_i) ∑_{j ∈ N_i} y_j - δ y_i`, whose solutions on `[0, ∞)` are those of
  `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`, has a unique equilibrium `y* ≠ 0` in
  `[0, 1]ⁿ`, and every solution with `y(0) ∈ [0, 1]ⁿ` and `y(0) ≠ 0` tends to `y*`.

The all-healthy state is absorbing and is the stationary law, so the total variation distance
between the law at time `t` and the stationary law is the survival probability (the source's
Eqs. (A.30)–(A.34)), and the worst initial law is a point mass. Item 2 therefore says that the
mixing time `t_mix(ε)` is at most `⌈log (n / ε) / log (1 / λ_max((1 - δ) I + β A))⌉`, which is
`O(log n)`; for `δ > 0` and `β ≥ 0`, `λ_max((1 - δ) I + β A) = 1 - δ + β λ_max(A)`, which is less
than `1` under the hypothesis.

The parameters are probabilities. The stationary-law clause needs `δ > 0` and `β < 1`: for
`δ = 0` no infected node recovers, and for `β = 1` no infected node with an infected neighbour
does, so in both cases the all-infected state of a connected graph with two or more nodes is also
absorbing and the stationary law is not unique. The fixed-point clause needs `δ < 1`, as the
source's arguments assume: for `δ = 1` the map `Φ` on the path with three nodes and `β = 1`
(where `β λ_max(A) / δ = √2`) sends the indicator of the middle node to the indicator of the two
ends and back, so its iterates do not converge.

The continuous-time clause is the special case `C = β • A`, `e = fun _ => δ` of the wanted
Lajmanovich–Yorke theorem of `WantedExt.Biology.Epidemiology.MultigroupSISThresholdWanted`,
`exists_endemic_of_one_lt_persistenceNumber`. The hypothesis `β λ_max(A) / δ > 1` forces `β > 0`
and at least two nodes, so `β • A` is irreducible and
`LevinsNetwork.persistenceNumber (β • A) (fun _ => δ)` is `β λ_max(A) / δ`, both by the wanted
theorem `WantedExt.Biology.NIMFASpectralThresholdWanted.nimfa_spectral_threshold` (whose
spectral radius `ρ` of `A` is `λ_max(A)`); and an equilibrium in `[0, 1]ⁿ` other than `0` is a
constant solution, so it is the attracting equilibrium. A proof can reuse those statements.

Source: N. Azizan Ruhi, H. J. Ahn and B. Hassibi, "Analysis of Exact and Approximated Epidemic
Models over Complex Networks", arXiv:1609.09565v1 (2016), Section 2: the stationary law in
Section 2.1.1, Proposition 2.5 (item 1, linear bound), Proposition 2.10 (item 1, survival bound),
Theorem 2.6 and Eqs. (A.30)–(A.42) (item 2), Lemma 2.2 and Theorems 2.3 and 2.4 (item 3);
H. J. Ahn and B. Hassibi, CDC 2013, https://doi.org/10.1109/CDC.2013.6760600, and CDC 2014,
https://doi.org/10.1109/CDC.2014.7040364. The continuous-time clause is the endemic case of the
theorem of A. Lajmanovich and J. A. Yorke, Math. Biosci. 28 (1976), 221–236, for the contact
matrix `β A`. -/
theorem_wanted exact_sis_chain_and_mean_field_fixed_point (hG : G.Connected) (β δ : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    let S := transitionMatrix G β δ
    let Φ := meanFieldMap G β δ
    let A := G.adjMatrix ℝ
    let lam := sSup (spectrum ℝ A)
    let lamM := sSup (spectrum ℝ ((1 - δ) • (1 : Matrix V V ℝ) + β • A))
    (0 < δ → β < 1 → ∀ μ : Finset V → ℝ, (∀ X, 0 ≤ μ X) → ∑ X, μ X = 1 →
      (μ ᵥ* S = μ ↔ μ = Pi.single ∅ 1)) ∧
    (∀ μ : Finset V → ℝ, (∀ X, 0 ≤ μ X) → ∑ X, μ X = 1 → ∀ (t : ℕ) (i : V),
      marginal G β δ μ (t + 1) i ≤
        (1 - δ) * marginal G β δ μ t i + β * ∑ j with G.Adj i j, marginal G β δ μ t j) ∧
    (∀ (X : Finset V) (t : ℕ), survivalProb G β δ X t ≤ 1 - ∏ i ∈ X, (1 - Φ^[t] 1 i)) ∧
    (0 < δ → β * lam / δ < 1 → ∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
      Real.log (Fintype.card V / ε) ≤ t * Real.log lamM⁻¹ →
        ∀ X : Finset V, survivalProb G β δ X t ≤ ε) ∧
    (0 < δ → (1 < β * lam / δ ↔ 1 < lamM)) ∧
    (0 < δ → δ < 1 → 1 < β * lam / δ →
      ∃ x : V → ℝ, (x ∈ Set.Icc 0 1 ∧ x ≠ 0 ∧ Φ x = x) ∧
        (∀ y ∈ Set.Icc (0 : V → ℝ) 1, y ≠ 0 → Φ y = y → y = x) ∧
        ∀ p ∈ Set.Icc (0 : V → ℝ) 1, p ≠ 0 → Tendsto (fun t : ℕ => Φ^[t] p) atTop (𝓝 x)) ∧
    (0 < δ → 1 < β * lam / δ →
      ∃ y : V → ℝ, (y ∈ Set.Icc 0 1 ∧ y ≠ 0 ∧ LevinsNetwork.field (β • A) (fun _ => δ) y = 0) ∧
        (∀ z ∈ Set.Icc (0 : V → ℝ) 1, z ≠ 0 → LevinsNetwork.field (β • A) (fun _ => δ) z = 0 →
          z = y) ∧
        ∀ q : ℝ → V → ℝ, LevinsNetwork.IsSolution (β • A) (fun _ => δ) q →
          q 0 ∈ Set.Icc 0 1 → q 0 ≠ 0 → Tendsto q atTop (𝓝 y))

end WantedExt.Biology.Epidemiology.ExactNetworkSISChainWanted
