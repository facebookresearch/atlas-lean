/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# Statements for optimal edge colourings of graphs (Section 9)

`Prop`-valued statements of the results of Section 9 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. Graphs are sets of two-element
vertex sets; $\Delta(G)$ and $\delta(G)$ are expressed through an explicit integer $\Delta$
that is attained, resp. a vertex of minimum degree.

## Main definitions

* `Obs91Statement`, `Lemma92Statement`, `Obs94Statement`, `Thm95Statement`
  (Glock–Kühn–Osthus), `Cor96Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Observation 9.1.** Let $G$ be a bipartite graph with parts $A$, $B$ whose vertices in
$A$ have degree at least $\delta_A$ and whose vertices in $B$ have degree at least
$\delta_B$. If $|A| \le |B|$ and $\delta_A + \delta_B \ge |A|$, then $G$ has a matching
covering $A$. -/
def Obs91Statement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (A B : Finset W) (G : Finset (Finset W)),
    Disjoint A B → (∀ e ∈ G, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) →
  ∀ dA dB : ℕ, (∀ a ∈ A, dA ≤ degree G a) → (∀ b ∈ B, dB ≤ degree G b) →
    A.card ≤ B.card → A.card ≤ dA + dB →
  ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ A ⊆ M.biUnion id

/-- **Lemma 9.2 (edge colourings with forbidden colours).** Let $\delta \in (0, 1)$, $G$ a graph
on $n$ vertices, $C$ a set of colours with $|C| \ge 7\delta n$, and $C_w \subseteq C$ for each
vertex $w$ such that (i) $d_G(w) \le |C| - |C_w|$, (ii) some $U$ with $|U| \le \delta n$ meets
every edge, (iii) $|C_w| \le \delta n$, and (iv) every colour lies in $C_w$ for at most
$\delta n$ vertices $w$. Then $G$ has a proper edge colouring $\varphi$ into $C$ with
$\varphi(uv) \notin C_u \cup C_v$ for every edge $uv$. -/
def Lemma92Statement : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)),
    (∀ e ∈ G, e.card = 2) →
  ∀ (κ : Type) [DecidableEq κ] [Nonempty κ] (C : Finset κ), 7 * δ * Fintype.card V ≤ (C.card : ℝ) →
  ∀ Cw : V → Finset κ, (∀ w, Cw w ⊆ C) → (∀ w, degree G w + (Cw w).card ≤ C.card) →
    (∃ U : Finset V, (U.card : ℝ) ≤ δ * Fintype.card V ∧ ∀ e ∈ G, (e ∩ U).Nonempty) →
    (∀ w, ((Cw w).card : ℝ) ≤ δ * Fintype.card V) →
    (∀ c ∈ C, ((univ.filter fun w => c ∈ Cw w).card : ℝ) ≤ δ * Fintype.card V) →
  ∃ φ : Finset V → κ, IsProperEdgeColoring G φ ∧ ∀ e ∈ G, φ e ∈ C ∧ ∀ w ∈ e, φ e ∉ Cw w

/-- **Observation 9.4 (robustness of lower regularity).** Let $\alpha, \xi, \rho \in (0, 1)$.
(9.4.1) If $R \subseteq E(G)$ is lower $(\rho, \xi, G)$-regular and $R' \subseteq R$ with
$\Delta(R - R') \le \alpha v(G)$, then $R'$ is lower $(\rho, \xi + \alpha^{1/2}, G)$-regular.
(9.4.2) If the graph $G$ on the vertex set $X$ is lower $(\rho, \xi)$-regular and $G \subseteq
H$ with $v(H) \le (1 + \alpha\xi) v(G)$, then $H$ is lower
$(\rho(1 - \alpha)^2, \xi/(1 - \alpha))$-regular. -/
def Obs94Statement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (∀ G R R' : Finset (Finset V), R ⊆ G → IsLowerReg R G ρ ξ → R' ⊆ R →
      (∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) →
      IsLowerReg R' G ρ (ξ + α ^ (1 / 2 : ℝ))) ∧
    (∀ (X : Finset V) (G H : Finset (Finset V)), (∀ e ∈ G, e ⊆ X) → G ⊆ H →
      (∀ e ∈ H, e.card = 2) → IsLowerRegGraphOn X G ρ ξ →
      (Fintype.card V : ℝ) ≤ (1 + α * ξ) * X.card →
      IsLowerRegGraphOn univ H (ρ * (1 - α) ^ 2) (ξ / (1 - α)))

/-- **Theorem 9.5 (Glock–Kühn–Osthus).** For $0 < 1/n_0 \ll \nu, \varepsilon \ll p < 1$ and
$n \ge n_0$: let $G$ be a lower $(p, \varepsilon)$-regular graph on $n$ vertices with
$\Delta(G) - \delta(G) \le \nu n$, and $\mathrm{def}(v) = \Delta(G) - d_G(v)$. If $n$ is even
and $\mathrm{def}(w) \le \sum_{v \ne w} \mathrm{def}(v)$ for some vertex $w$ of minimum degree,
then $\chi'(G) = \Delta(G)$ (S. Glock, D. Kühn and D. Osthus, J. Combin. Theory Ser. B 118
(2016), Theorem 1.6 and the remark below it). -/
def Thm95Statement : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ νε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) → IsLowerRegGraphOn univ G p νε.2 →
  ∀ Δ : ℕ, (∀ v, degree G v ≤ Δ) → (∃ v, degree G v = Δ) →
    (∀ v, (Δ : ℝ) - degree G v ≤ νε.1 * n) → Even n →
    (∃ w, (∀ v, degree G w ≤ degree G v) ∧
      Δ - degree G w ≤ ∑ v ∈ univ.erase w, (Δ - degree G v)) →
    EdgeColorable G Δ

/-- **Corollary 9.6.** For $0 < 1/n_0 \ll \eta, \varepsilon \ll p < 1$ and $n \ge n_0$: if
$G$ is a lower $(p, \varepsilon)$-regular graph on $n$ vertices with
$\Delta(G) - \delta(G) \le \eta n$ and at least $\Delta(G)$ vertices of degree less than
$\Delta(G)$, then $\chi'(G) = \Delta(G)$. -/
def Cor96Statement : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ ηε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) → IsLowerRegGraphOn univ G p ηε.2 →
  ∀ Δ : ℕ, (∀ v, degree G v ≤ Δ) → (∃ v, degree G v = Δ) →
    (∀ v, (Δ : ℝ) - degree G v ≤ ηε.1 * n) →
    Δ ≤ (univ.filter fun v => degree G v < Δ).card →
    EdgeColorable G Δ

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
