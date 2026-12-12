/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sym

/-!
# Statements for FPP-extremal, large and medium edges (Sections 5 and 6)

`Prop`-valued statements of the results of Sections 5 and 6 of D. Y. Kang, T. Kelly,
D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of
Math. 198 (2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. The constant
hierarchies are encoded as described in `EFLStatements.Tools`.

## Main definitions

* `Lemma51Statement`, `Obs52Statement`, `Prop53Statement`, `Prop54Statement`,
  `Prop55Statement` (Section 5).
* `Thm61Statement`, `Lemma62Statement`, `Prop63Statement`, `Thm64ConstStatement`,
  `Thm64Statement` (Molloy–Reed), `Cor65Statement`, `Prop68Statement`, `Prop69Statement`,
  `Prop610Statement` (Section 6).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Lemma 5.1.** For every sufficiently small $\delta > 0$ and every sufficiently large $n$,
every linear hypergraph on $n$ vertices all of whose edges have at least $(1 - \delta)\sqrt n$
vertices has a proper edge colouring with $n$ colours in which every colour is assigned to at
most two edges. (Hierarchy $0 < 1/n_0 \ll \delta \ll 1$.) -/
def Lemma51Statement : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H →
    (∀ e ∈ H, (1 - δ) * Real.sqrt n ≤ (e.card : ℝ)) →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Observation 5.2.** Let $H$ be a linear hypergraph on $n$ vertices. If the complement of
the line graph of $H$ has a matching of size $e(H) - n$ (a set $P$ of pairs of disjoint edges
of $H$, no edge in two pairs), then $H$ has a proper edge colouring with $n$ colours in which
every colour is assigned to at most two edges. Here $e(H) - n$ is truncated at $0$. -/
def Obs52Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V →
  ∀ P : Finset (Finset V × Finset V),
    (∀ p ∈ P, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2 ∧ Disjoint p.1 p.2) →
    (P.image Prod.fst ∪ P.image Prod.snd).card = 2 * P.card →
    P.card = H.card - Fintype.card V →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Proposition 5.3.** Let $H$ be a linear hypergraph on $n$ vertices and $t = e(H) - n$
(truncated at $0$). If $e_1, \dots, e_{2t}$ (here $a_1, \dots, a_t, b_1, \dots, b_t$) are
distinct pairwise intersecting edges of $H$ such that $\{a_i, b_i\}$ is a useful pair for every
$i$, then $H$ has a proper edge colouring with $n$ colours in which every colour is assigned to
at most two edges. -/
def Prop53Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V →
  ∀ a b : Fin (H.card - Fintype.card V) → Finset V,
    Function.Injective (Sum.elim a b) → (∀ x, Sum.elim a b x ∈ H) →
    (∀ x y, x ≠ y → (Sum.elim a b x ∩ Sum.elim a b y).Nonempty) →
    (∀ i, IsUsefulPair H (a i) (b i)) →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Proposition 5.4.** Let $H$ be a linear hypergraph on $n$ vertices and $\{A, B\}$ a
partition of $H$ with $|A| + |B| - n \le |A|/4$. If every pair of distinct intersecting edges
of $A$ is useful, then $H$ has a proper edge colouring with $n$ colours in which every colour
is assigned to at most two edges. -/
def Prop54Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V →
  ∀ A B : Finset (Finset V), A ∪ B = H → Disjoint A B →
    (A.card : ℝ) + B.card - Fintype.card V ≤ A.card / 4 →
    (∀ e ∈ A, ∀ f ∈ A, e ≠ f → (e ∩ f).Nonempty → IsUsefulPair H e f) →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Proposition 5.5.** For every sufficiently small $\delta > 0$ and every sufficiently large
$n$: let $k \in \mathbb N$ with $(k-1)^2 + k + 1 \le n \le k^2 + k + 1$, let $H$ be a linear
hypergraph on $n$ vertices all of whose edges have at least $(1 - \delta)\sqrt n$ vertices, let
$e \ne f$ be intersecting edges with at most $k$ vertices, let $w \in e \cap f$, and let $m$ be
the number of edges with at most $k - 1$ vertices containing $w$. If $e$ or $f$ has at most
$k - 1$ vertices, or $m \le 1/(3\delta)$, then $\{e, f\}$ is useful. (Hierarchy
$0 < 1/n_0 \ll \delta \ll 1$.) -/
def Prop55Statement : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ k : ℕ, (k - 1) ^ 2 + k + 1 ≤ n →
  n ≤ k ^ 2 + k + 1 → ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, (1 - δ) * Real.sqrt n ≤ (e.card : ℝ)) →
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → e.card ≤ k → f.card ≤ k → ∀ w ∈ e ∩ f,
    (e.card + 1 ≤ k ∨ f.card + 1 ≤ k ∨
      ((H.filter fun g => w ∈ g ∧ g.card + 1 ≤ k).card : ℝ) ≤ 1 / (3 * δ)) →
    IsUsefulPair H e f

/-- **Theorem 6.1 (colouring large and medium edges).** For constants
$0 < 1/n_0 \ll 1/r_0 \ll 1/r_1, \beta \ll \gamma_1 \ll \sigma \ll \delta \ll \gamma_2 \ll 1$
and $n \ge n_0$: if $H$ is a linear hypergraph on $n$ vertices all of whose edges have more
than $r_1$ vertices, then $H$ has a Type A colouring ((6.1:a), `IsTypeAColoring`) or the
FPP-extremal edges have volume at least $1 - \delta$ and $H$ has a Type B colouring ((6.1:b),
`IsTypeBColoring`). -/
def Thm61Statement : Prop :=
  ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ σ in 𝓝[>] (0 : ℝ),
  ∀ᶠ γ₁ in 𝓝[>] (0 : ℝ), ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ r₀ in atTop,
  ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, q.1 < e.card) →
    (∃ c, IsTypeAColoring H q.1 r₀ q.2 γ₁ σ c) ∨ ∃ c, IsTypeBColoring H q.1 r₀ q.2 γ₁ δ γ₂ c

/-- **Lemma 6.2 (reordering lemma).** Let $0 < \tau < 1$ and $K \ge 1$ with
$1 - \tau - 7\tau^{1/4}/K > 0$. For every sufficiently large $r_1$, every linear hypergraph
$H$ on $n$ vertices all of whose edges have at least $r_1$ vertices has a linear order of its
edges (a rank function injective on $H$) such that either (6.2:a) every edge has backward
degree at most $(1 - \tau) n$, or (6.2:b) for some edge $e^*$ the set
$W = \{f \preceq e^* : |f| \le (1 + 3\tau^{1/4}K^4)|e^*|\}$ satisfies (W1)
$\max_W |e| \le (1 + 3\tau^{1/4}K^4) \min_W |e|$, (W2) $\mathrm{vol}(W) \ge
(1 - \tau - 7\tau^{1/4}/K)^2/(1 + 3\tau^{1/4}K^4)$, (O1) every $f \succ e^*$ has backward
degree at most $(1 - \tau) n$, and (O2) $f \preceq e \preceq e^*$ implies $|f| \ge |e|$.
The paper only asserts the existence of such a $W \subseteq H$ with last edge $e^*$; the
explicit form of $W$ is the one its proof constructs, and implies the paper's statement. -/
def Lemma62Statement : Prop :=
  ∀ τ K : ℝ, 0 < τ → τ < 1 → 1 ≤ K → 0 < 1 - τ - 7 * τ ^ (1 / 4 : ℝ) / K →
  ∀ᶠ r₁ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
    IsLinear H → (∀ e ∈ H, r₁ ≤ e.card) →
  ∃ rk : Finset V → ℕ, Set.InjOn rk H ∧
    ((∀ e ∈ H, (predDeg H rk e : ℝ) ≤ (1 - τ) * Fintype.card V) ∨
     ∃ e' ∈ H,
       (∀ e ∈ H.filter (fun f => rk f ≤ rk e' ∧
            (f.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * e'.card),
         ∀ f ∈ H.filter (fun f => rk f ≤ rk e' ∧
            (f.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * e'.card),
         (e.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * f.card) ∧
       (1 - τ - 7 * τ ^ (1 / 4 : ℝ) / K) ^ 2 / (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) ≤
         vol (H.filter fun f => rk f ≤ rk e' ∧
           (f.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * e'.card) ∧
       (∀ f ∈ H, rk e' < rk f → (predDeg H rk f : ℝ) ≤ (1 - τ) * Fintype.card V) ∧
       ∀ e ∈ H, ∀ f ∈ H, rk f ≤ rk e → rk e ≤ rk e' → e.card ≤ f.card)

/-- **Proposition 6.3.** Let $\alpha_1, \alpha_2, \tau \ge 0$, let $H$ be a linear hypergraph
on $n$ vertices all of whose edges have at least $1 + \alpha_2$ vertices, let $e \in H$ with
$r = |e| > 1 + \alpha_2$, let $m_1 = |\{f \in N(e) : |f| \ge (1 + \alpha_1) r\}|$ and
$m_2 = |\{f \in N(e) : (1 + \alpha_1) r > |f| \ge r/(1 + \alpha_2)\}|$. Then (i)
$(1 + \alpha_1) m_1 + m_2/(1 + \alpha_2) \le n + (1 + \alpha_2) n/(r - 1 - \alpha_2)$, and
(ii) if $m_1 + m_2 \ge (1 - \tau) n$ and $\alpha_1 > 0$, then
$m_1 \le (\tau + (1 + \alpha_2)(1 + \alpha_2 r)/(r - 1 - \alpha_2)) \, n/\alpha_1$. -/
def Prop63Statement : Prop :=
  ∀ α₁ α₂ τ : ℝ, 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ τ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    (∀ e ∈ H, 1 + α₂ ≤ (e.card : ℝ)) → ∀ e ∈ H, 1 + α₂ < (e.card : ℝ) →
    let n : ℝ := Fintype.card V
    let r : ℝ := e.card
    let m₁ : ℝ := ((nbrs H e).filter fun f => (1 + α₁) * r ≤ (f.card : ℝ)).card
    let m₂ : ℝ := ((nbrs H e).filter fun f =>
      (f.card : ℝ) < (1 + α₁) * r ∧ r / (1 + α₂) ≤ (f.card : ℝ)).card
    (1 + α₁) * m₁ + m₂ / (1 + α₂) ≤ n + (1 + α₂) * n / (r - 1 - α₂) ∧
      ((1 - τ) * n ≤ m₁ + m₂ → 0 < α₁ →
        m₁ ≤ (τ + (1 + α₂) * (1 + α₂ * r) / (r - 1 - α₂)) * (n / α₁))

/-- **Theorem 6.4 with constants $c$, $k$.** For every $\zeta \in (0, 1]$ and every
sufficiently large integer $\Delta$: every graph $G$ with $\Delta(G) \le \Delta$ in which every
neighbourhood spans at most $(1 - \zeta)\binom{\Delta}{2}$ edges has chromatic number at most
$(1 - c\zeta^k)\Delta$. Theorem 6.4 is the case $c = e^{-6}$, $k = 1$; the proof of
Theorem 6.1 only needs some explicit $c > 0$ and $k \ge 1$. -/
def Thm64ConstStatement (c : ℝ) (k : ℕ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∀ᶠ Δ : ℕ in atTop,
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    G.maxDegree ≤ Δ →
    (∀ v, (((G.neighborFinset v).sym2.filter fun z => z ∈ G.edgeFinset).card : ℝ) ≤
      (1 - ζ) * (Δ.choose 2 : ℕ)) →
    G.Colorable ⌊(1 - c * ζ ^ k) * Δ⌋₊

/-- **Theorem 6.4 (Molloy–Reed).** For $0 < 1/\Delta \ll \zeta \le 1$: every graph $G$ with
$\Delta(G) \le \Delta$ and $e(G[N(v)]) \le (1 - \zeta)\binom{\Delta}{2}$ for every vertex $v$
satisfies $\chi(G) \le (1 - \zeta/e^6)\Delta$ (M. Molloy and B. Reed, *Graph Colouring and the
Probabilistic Method*, Theorem 10.5). -/
def Thm64Statement : Prop :=
  Thm64ConstStatement (Real.exp (-6)) 1

/-- **Corollary 6.5.** For $0 < 1/n_0, 1/r \ll \alpha \ll \zeta < 1$, $n \ge n_0$ and
$r \le (1 - \zeta)\sqrt n$: every linear hypergraph on $n$ vertices all of whose edges have
between $r$ and $(1 + \alpha) r$ vertices has $\chi'(H) \le (1 - \zeta/500) n$. -/
def Cor65Statement : Prop :=
  ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = p.1 →
    (p.2 : ℝ) ≤ (1 - ζ) * Real.sqrt p.1 → ∀ H : Finset (Finset V), IsLinear H →
    (∀ e ∈ H, p.2 ≤ e.card ∧ (e.card : ℝ) ≤ (1 + α) * p.2) →
    EdgeColorable H ⌊(1 - ζ / 500) * p.1⌋₊

/-- **Proposition 6.8.** Let $\alpha > 0$, $r \ge 1$, and let $H$ be a linear hypergraph on $n$
vertices all of whose edges have at least $r + 1$ vertices. (i) If $M_1, \dots, M_t$ are
pairwise edge-disjoint matchings each covering at least $\alpha n$ vertices, then
$t \le n/(\alpha r)$. (ii) If $\alpha < 1$, there is an $\alpha$-bounded proper edge colouring
of $H$ using at most $\chi'(H) + 2n/(\alpha^2 r)$ colours (stated for every $k$ with $H$
$k$-edge-colourable in place of $\chi'(H)$). -/
def Prop68Statement : Prop :=
  ∀ α : ℝ, 0 < α → ∀ r : ℕ, 1 ≤ r →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V → (∀ e ∈ H, r + 1 ≤ e.card) →
    (∀ (t : ℕ) (M : Fin t → Finset (Finset V)),
        (∀ i, M i ⊆ H ∧ (M i : Set (Finset V)).PairwiseDisjoint id) →
        Pairwise (fun i j => Disjoint (M i) (M j)) →
        (∀ i, α * Fintype.card V ≤ (((M i).biUnion id).card : ℝ)) →
        (t : ℝ) ≤ Fintype.card V / (α * r)) ∧
    (α < 1 → ∀ k : ℕ, EdgeColorable H k →
      ∃ c : Finset V → ℕ, IsProperEdgeColoring H c ∧ IsBoundedColoring H c α ∧
        ((H.image c).card : ℝ) ≤ k + 2 * Fintype.card V / (α ^ 2 * r))

/-- **Proposition 6.9 (greedy colouring from lists).** Let $\alpha_1, \alpha_2 \in (0, 1)$.
For every sufficiently large $r$ and then every sufficiently large $n$: if $\preceq$ is a
linear order of the edges of a linear hypergraph $H$ on $n$ vertices all of whose edges have
at least $r$ vertices, and every edge $e$ has a list $C(e)$ with
$|C(e)| \ge d^{\preceq}(e) + \alpha_1 n$, then $H$ has an $\alpha_2$-bounded proper edge
colouring $\varphi$ with $\varphi(e) \in C(e)$ for every edge. (Hierarchy
$0 < 1/n_0 \ll 1/r \ll \alpha_1, \alpha_2 < 1$.) -/
def Prop69Statement : Prop :=
  ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ r in atTop, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (rk : Finset V → ℕ), IsLinear H → Set.InjOn rk H →
    (∀ e ∈ H, r ≤ e.card) → ∀ (κ : Type) [DecidableEq κ] [Nonempty κ]
    (L : Finset V → Finset κ), (∀ e ∈ H, (predDeg H rk e : ℝ) + α₁ * n ≤ ((L e).card : ℝ)) →
  ∃ c : Finset V → κ, IsProperEdgeColoring H c ∧ (∀ e ∈ H, c e ∈ L e) ∧
    IsBoundedColoring H c α₂

/-- **Proposition 6.10.** For $0 < 1/n_0 \ll 1/r_0 \ll 1/r_1 \ll \gamma < 1$ and $n \ge n_0$:
every linear hypergraph on $n$ vertices all of whose edges have between $r_1$ and $r_0$
vertices has a $\gamma$-bounded proper edge colouring using at most $\gamma n$ colours. -/
def Prop610Statement : Prop :=
  ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ r₁ in atTop, ∀ᶠ r₀ in atTop, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, r₁ ≤ e.card ∧ e.card ≤ r₀) →
  ∃ c : Finset V → ℕ, IsProperEdgeColoring H c ∧ IsBoundedColoring H c γ ∧
    ((H.image c).card : ℝ) ≤ γ * n

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
