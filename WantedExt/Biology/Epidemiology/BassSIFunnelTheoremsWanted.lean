/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Logic.Relation

/-!
# Funnel theorems for the Bass and SI models on networks

In the Bass/SI model on a network with a finite set `M` of nodes, each node is a nonadopter
(susceptible) or an adopter (infected). Initial states are independent, node `j` being an
initial adopter with probability `I⁰_j ∈ [0, 1)`. A nonadopter `j` adopts at rate
`λ_j = p_j + ∑_k q_{k,j} X_k`, where `X_k ∈ {0, 1}` is the state of `k`, `p_j ≥ 0` is the
external rate and `q_{k,j} ≥ 0` the peer rate of `k` on `j` (an edge `k → j` when
`q_{k,j} > 0`); adoption is permanent, and every node can adopt: `I⁰_j > 0` or `p_j > 0`. The
SI model is the case `p ≡ 0`, the Bass model the case `I⁰ ≡ 0`.

The model is the continuous-time Markov chain on the sets of adopters whose rate matrix is
`rateMatrix`, studied through its transition function
`ProbabilityTheory.ctmcTransition Q t = exp (t • Q)`; `noninfectionProb I0 p q Ω t` is the
probability `[S_Ω](t)` that no node of `Ω` is an adopter at time `t`.

`funnel_theorems` states Fibich, Levin and Schochet's two theorems:

* **Non-negative correlation of non-infection** (Theorem 3.1): for pairwise disjoint
  `Ω_1, …, Ω_L`, `[S_{∪ Ω_l}] ≥ ∏ [S_{Ω_l}]`, strictly for `t > 0` if some node is
  influential to two of the sets, and with equality otherwise.
* **Funnel theorem** (Theorems 4.1 and 4.2, with (4.2) and Lemma 4.1): for a partition
  `{A_1, …, A_L, {j}}` of the nodes,
  `[S_j] ≥ ∏ [S_j^{A_l, p_j}] / ([S_j^{p_j}])^{L-1}`, where `[S_j^{p_j}] = (1 - I⁰_j) e^{-p_j t}`;
  equality holds if `j` is a funnel node (for instance a vertex cut) and the inequality is
  strict for `t > 0` otherwise.

Source: Gadi Fibich, Tomer Levin and Steven Schochet, "Funnel theorems for spreading on
networks", Chaos: An Interdisciplinary Journal of Nonlinear Science 35 (2025), 073109,
https://doi.org/10.1063/5.0269855; numbering as in arXiv:2411.12037v1: Section 2 (the model
(2.1) and Definition 2.2), Theorem 3.1, Definitions 4.1–4.5, Theorem 4.1 with (4.2),
Lemma 4.1 and Theorem 4.2.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.BassSIFunnelTheoremsWanted

open Finset Matrix ProbabilityTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **Adoption rate in the Bass/SI model.** When `S` is the set of adopters, a nonadopter `j`
adopts at rate `λ_j = p_j + ∑_{k ∈ S} q_{k,j}`: its external rate `p_j` plus the peer rate
`q_{k,j}` of each adopter `k` (Fibich, Levin and Schochet, (2.1d)). -/
def adoptionRate (p : M → ℝ) (q : M → M → ℝ) (S : Finset M) (j : M) : ℝ :=
  p j + ∑ k ∈ S, q k j

/-- **Rate matrix of the Bass/SI model on a network.** The state is the set `S` of adopters.
From `S` the chain jumps to `insert j S` at rate `adoptionRate p q S j` for each node `j ∉ S`,
and makes no other jump; the diagonal entry is minus the total rate `∑_{j ∉ S} λ_j` of leaving
`S` (Fibich, Levin and Schochet, (2.1d)–(2.1f)). -/
noncomputable def rateMatrix (p : M → ℝ) (q : M → M → ℝ) : Matrix (Finset M) (Finset M) ℝ :=
  fun S T =>
    if T = S then -∑ j ∈ univ \ S, adoptionRate p q S j
    else ∑ j ∈ univ \ S, if T = insert j S then adoptionRate p q S j else 0

/-- **Initial law of the Bass/SI model.** The initial states are independent and node `j` is
an initial adopter with probability `I⁰_j`, so the set of initial adopters is `S` with
probability `∏_{j ∈ S} I⁰_j ∏_{j ∉ S} (1 - I⁰_j)` (Fibich, Levin and Schochet,
(2.1a)–(2.1c)). -/
def initialLaw (I0 : M → ℝ) (S : Finset M) : ℝ :=
  (∏ j ∈ S, I0 j) * ∏ j ∈ univ \ S, (1 - I0 j)

/-- **Nonadoption probability `[S_Ω](t)`** of the Bass/SI model with initial adoption
probabilities `I0`, external rates `p` and peer rates `q`: the probability that no node of `Ω`
is an adopter at time `t`. The set of adopters starts with law `initialLaw I0` and moves with
the transition function `exp (t • rateMatrix p q)`, so its law at time `t` is
`initialLaw I0 ᵥ* ctmcTransition (rateMatrix p q) t`, and `[S_Ω](t)` is the total mass of the
sets `T` disjoint from `Ω` (Fibich, Levin and Schochet, (2.3)). -/
noncomputable def noninfectionProb (I0 p : M → ℝ) (q : M → M → ℝ) (Ω : Finset M) (t : ℝ) : ℝ :=
  ∑ T ∈ univ.filter (fun T => Disjoint Ω T),
    (initialLaw I0 ᵥ* ctmcTransition (rateMatrix p q) t) T

/-- **Influential node** (Fibich, Levin and Schochet, Definition 2.2). In the directed network
whose edges are the pairs `k → i` with `q k i > 0`, node `m` is influential to `Ω` if `m ∈ Ω`
or there is a directed path from `m` to a node of `Ω`. -/
def IsInfluential (q : M → M → ℝ) (m : M) (Ω : Finset M) : Prop :=
  ∃ k ∈ Ω, Relation.ReflTransGen (fun a b => 0 < q a b) m k

/-- **The peer rates of the network `𝒩^{A, p_j}`** (Fibich, Levin and Schochet,
Definition 4.2): every internal influence on `j` that does not come from `A` is removed,
`q_{k,j} := 0` for `k ∉ A`, and all other peer rates are kept. The network `𝒩^{A, p_j}` keeps
the initial adoption probabilities and external rates. With `A = ∅` it is the network
`𝒩^{p_j}` of Definition 4.3, in which `j` adopts only externally. -/
def restrictInfluence (q : M → M → ℝ) (j : M) (A : Finset M) : M → M → ℝ :=
  fun k i => if i = j ∧ k ∉ A then 0 else q k i

/-- **Funnel node** (Fibich, Levin and Schochet, Definition 4.4). Node `j` is a funnel node of
the sets `A l` if no node other than `j` is influential to `j` both in `𝒩^{A l}` and in
`𝒩^{A l'}` for some `l ≠ l'`, where the edges of `𝒩^{A l}` are those of the peer rates
`restrictInfluence q j (A l)`: the edges of the network except those into `j` from outside
`A l`. -/
def IsFunnelNode {L : ℕ} (q : M → M → ℝ) (j : M) (A : Fin L → Finset M) : Prop :=
  ∀ m, m ≠ j → ∀ l l', l ≠ l' →
    ¬ (IsInfluential (restrictInfluence q j (A l)) m {j} ∧
      IsInfluential (restrictInfluence q j (A l')) m {j})

/-- **Vertex cut** (Fibich, Levin and Schochet, Definition 4.5). Node `j` is a vertex cut
between the sets `A l` if removing `j` disconnects them from each other: for `l ≠ l'` there is
no directed path from a node of `A l` to a node of `A l'` along edges `k → i` with
`q k i > 0` and `k, i ≠ j`. -/
def IsVertexCut {L : ℕ} (q : M → M → ℝ) (j : M) (A : Fin L → Finset M) : Prop :=
  ∀ l l', l ≠ l' → ∀ a ∈ A l, ∀ b ∈ A l',
    ¬ Relation.ReflTransGen (fun x y => x ≠ j ∧ y ≠ j ∧ 0 < q x y) a b

/-- **Funnel theorems for the Bass and SI models on networks** (Fibich, Levin and Schochet,
Theorems 3.1, 4.1 and 4.2). Consider the Bass/SI model on a finite set `M` of nodes with
initial adoption probabilities `0 ≤ I⁰_j < 1`, external rates `p_j ≥ 0` and peer rates
`q_{k,j} ≥ 0`, in which every node can adopt externally: `I⁰_j > 0` or `p_j > 0`. Write
`[S_Ω](t)` for `noninfectionProb I0 p q Ω t`, and `[S_j^U](t)` for the probability that `j` is
a nonadopter at time `t` in the network `U`, which keeps `I0` and `p` and changes only the peer
rates. Then:

1. **Non-negative correlation of non-infection** (Theorem 3.1). For pairwise disjoint sets
   `Ω_1, …, Ω_L` of nodes, `[S_{Ω_1 ∪ ⋯ ∪ Ω_L}](t) ≥ ∏_l [S_{Ω_l}](t)` for all `t ≥ 0`. The
   inequality is strict for all `t > 0` if some node is influential to two different sets
   `Ω_l` and `Ω_{l'}`, and it is an equality for all `t ≥ 0` otherwise.
2. **External adoption alone** ((4.2)). In the network `𝒩^{p_j}`, with every internal
   influence on `j` removed, `[S_j^{p_j}](t) = (1 - I⁰_j) e^{-p_j t}` for all `t ≥ 0`.
3. **Funnel theorem** (Theorems 4.1 and 4.2, and Lemma 4.1). Let `j` be a node and
   `{A_1, …, A_L, {j}}` a partition of `M` with `L ≥ 1` nonempty parts `A_l`. Then
   `[S_j](t) ≥ ∏_l [S_j^{A_l, p_j}](t) / ([S_j^{p_j}](t))^{L - 1}` for all `t ≥ 0` (the funnel
   inequality), where `𝒩^{A_l, p_j}` removes the internal influences on `j` that do not come
   from `A_l`. If `j` is a vertex cut between the `A_l`, it is a funnel node of them. If `j` is
   a funnel node of the `A_l`, the funnel inequality is an equality for all `t ≥ 0`; otherwise
   it is strict for all `t > 0`. -/
theorem_wanted funnel_theorems (I0 p : M → ℝ) (q : M → M → ℝ)
    (hI0 : ∀ j, 0 ≤ I0 j ∧ I0 j < 1) (hp : ∀ j, 0 ≤ p j) (hq : ∀ k j, 0 ≤ q k j)
    (hadopt : ∀ j, 0 < I0 j ∨ 0 < p j) :
    (∀ (L : ℕ) (Ω : Fin L → Finset M), (Pairwise fun l l' => Disjoint (Ω l) (Ω l')) →
      (∀ t, 0 ≤ t →
        ∏ l, noninfectionProb I0 p q (Ω l) t ≤ noninfectionProb I0 p q (univ.biUnion Ω) t) ∧
      ((∃ l l', l ≠ l' ∧ ∃ m, IsInfluential q m (Ω l) ∧ IsInfluential q m (Ω l')) →
        ∀ t, 0 < t →
          ∏ l, noninfectionProb I0 p q (Ω l) t < noninfectionProb I0 p q (univ.biUnion Ω) t) ∧
      ((¬ ∃ l l', l ≠ l' ∧ ∃ m, IsInfluential q m (Ω l) ∧ IsInfluential q m (Ω l')) →
        ∀ t, 0 ≤ t →
          noninfectionProb I0 p q (univ.biUnion Ω) t = ∏ l, noninfectionProb I0 p q (Ω l) t)) ∧
    (∀ j t, 0 ≤ t →
      noninfectionProb I0 p (restrictInfluence q j ∅) {j} t =
        (1 - I0 j) * Real.exp (-(p j * t))) ∧
    (∀ (j : M) (L : ℕ) (A : Fin L → Finset M), 0 < L → (∀ l, (A l).Nonempty) →
      (∀ l, j ∉ A l) → (Pairwise fun l l' => Disjoint (A l) (A l')) →
      insert j (univ.biUnion A) = univ →
      (∀ t, 0 ≤ t →
        (∏ l, noninfectionProb I0 p (restrictInfluence q j (A l)) {j} t) /
            noninfectionProb I0 p (restrictInfluence q j ∅) {j} t ^ (L - 1) ≤
          noninfectionProb I0 p q {j} t) ∧
      (IsVertexCut q j A → IsFunnelNode q j A) ∧
      (IsFunnelNode q j A → ∀ t, 0 ≤ t →
        noninfectionProb I0 p q {j} t =
          (∏ l, noninfectionProb I0 p (restrictInfluence q j (A l)) {j} t) /
            noninfectionProb I0 p (restrictInfluence q j ∅) {j} t ^ (L - 1)) ∧
      (¬ IsFunnelNode q j A → ∀ t, 0 < t →
        (∏ l, noninfectionProb I0 p (restrictInfluence q j (A l)) {j} t) /
            noninfectionProb I0 p (restrictInfluence q j ∅) {j} t ^ (L - 1) <
          noninfectionProb I0 p q {j} t))

end WantedExt.Biology.Epidemiology.BassSIFunnelTheoremsWanted
