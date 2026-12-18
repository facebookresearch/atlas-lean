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
* `Thm61Statement`, `Lemma62Statement`, `Prop63Statement`, `Thm64ConstStatement`
  (Molloy–Reed), `Prop68Statement`, `Prop69Statement`, `Prop610Statement` (Section 6).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 5.1.** There is $\delta_0 > 0$ such that for every
$\delta \in (0, \delta_0)$ there is $n_0$ with the following property for every $n \ge n_0$. If $H$
is a linear hypergraph on a finite vertex set $V$ with $|V| = n$ (any two distinct edges share at
most one vertex) and every edge $e \in H$ has $|e| \ge (1 - \delta)\sqrt n$, then $H$ has a proper
edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get
distinct colours) in which every colour is used on at most two edges of $H$. (The paper's
hierarchy is $0 < 1/n_0 \ll \delta \ll 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 5.1)][kang2023efl]. -/
def Lemma51Statement : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H →
    (∀ e ∈ H, (1 - δ) * Real.sqrt n ≤ (e.card : ℝ)) →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Disjoint pairs of edges give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus,
Observation 5.2). Let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$.
Let $P$ be a set of ordered pairs $(e, f)$ of distinct disjoint edges of $H$ whose $2|P|$ entries
are pairwise distinct, with $|P| = \max(|H| - n, 0)$. Then $H$ has a proper edge colouring $c$ with
colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get distinct colours) in which
every colour is used on at most two edges of $H$. In the paper's terms, $P$ is a matching of
size $e(H) - n$ in the complement of the line graph of $H$; the paper does not assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 5.2)][kang2023efl]. -/
def Obs52Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V →
  ∀ P : Finset (Finset V × Finset V),
    (∀ p ∈ P, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2 ∧ Disjoint p.1 p.2) →
    (P.image Prod.fst ∪ P.image Prod.snd).card = 2 * P.card →
    P.card = H.card - Fintype.card V →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Useful pairs give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.3). Let
$H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$, and let $t = \max(|H| -
n, 0)$. Let $a_1, \dots, a_t, b_1, \dots, b_t$ be $2t$ distinct edges of $H$, any two of which
intersect, such that $\{a_i, b_i\}$ is useful for every $i$; here $N_H(e)$ denotes the set of edges
$g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$, and a pair $\{e, f\}$ is useful if $e, f \in
H$, $e \ne f$, $e \cap f \ne \emptyset$ and $|N_H(e) \cap N_H(f)| \le n - 2$. Then $H$ has a proper
edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get
distinct colours) in which every colour is used on at most two edges of $H$. The paper does not
assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.3)][kang2023efl]. -/
def Prop53Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V →
  ∀ a b : Fin (H.card - Fintype.card V) → Finset V,
    Function.Injective (Sum.elim a b) → (∀ x, Sum.elim a b x ∈ H) →
    (∀ x y, x ≠ y → (Sum.elim a b x ∩ Sum.elim a b y).Nonempty) →
    (∀ i, IsUsefulPair H (a i) (b i)) →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Useful pairs inside a large part give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus,
Proposition 5.4). Let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$,
and let $H = A \cup B$ with $A \cap B = \emptyset$ and $|A| + |B| - n \le |A|/4$ (in real
arithmetic). If every pair $\{e, f\}$ of distinct intersecting edges $e, f \in A$ is useful, where
$N_H(e)$ denotes the set of edges $g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$, and a pair
$\{e, f\}$ is useful if $e, f \in H$, $e \ne f$, $e \cap f \ne \emptyset$ and $|N_H(e) \cap N_H(f)|
\le n - 2$, then $H$ has a proper edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$
(distinct edges sharing a vertex get distinct colours) in which every colour is used on at most
two edges of $H$. The paper does not assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.4)][kang2023efl]. -/
def Prop54Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V →
  ∀ A B : Finset (Finset V), A ∪ B = H → Disjoint A B →
    (A.card : ℝ) + B.card - Fintype.card V ≤ A.card / 4 →
    (∀ e ∈ A, ∀ f ∈ A, e ≠ f → (e ∩ f).Nonempty → IsUsefulPair H e f) →
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.5.** There is $\delta_0 > 0$ such that for every
$\delta \in (0, \delta_0)$ there is $n_0$ with the following property. Let $n \ge n_0$ and $k \in
\mathbb N$ with $\max(k - 1, 0)^2 + k + 1 \le n \le k^2 + k + 1$ (the maximum matters only for $k =
0$, which is excluded once $n \ge 2$). Let $H$ be a linear hypergraph on a finite vertex set $V$
with $|V| = n$ in which every edge has at least $(1 - \delta)\sqrt n$ vertices, let $e \ne f$ be
intersecting edges of $H$ with $|e|, |f| \le k$, let $w \in e \cap f$, and let $m$ count the edges
of $H$ that contain $w$ and have at most $k - 1$ vertices. If $|e| \le k - 1$, or $|f| \le k -
1$, or $m \le 1/(3\delta)$, then $\{e, f\}$ is useful, that is, $|N_H(e) \cap N_H(f)| \le n - 2$,
where $N_H(e)$ is the set of edges $g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$. (The
paper's hierarchy is $0 < 1/n_0 \ll \delta \ll 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.5)][kang2023efl]. -/
def Prop55Statement : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ k : ℕ, (k - 1) ^ 2 + k + 1 ≤ n →
  n ≤ k ^ 2 + k + 1 → ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, (1 - δ) * Real.sqrt n ≤ (e.card : ℝ)) →
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → e.card ≤ k → f.card ≤ k → ∀ w ∈ e ∩ f,
    (e.card + 1 ≤ k ∨ f.card + 1 ≤ k ∨
      ((H.filter fun g => w ∈ g ∧ g.card + 1 ≤ k).card : ℝ) ≤ 1 / (3 * δ)) →
    IsUsefulPair H e f

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Theorem 6.1** (colouring large and medium edges). The
constants follow the paper's hierarchy $0 < 1/n_0 \ll 1/r_0 \ll 1/r_1, \beta \ll \gamma_1 \ll \sigma
\ll \delta \ll \gamma_2 \ll 1$, chosen from right to left: for every sufficiently small $\gamma_2 >
0$, then every sufficiently small $\delta > 0$, then every sufficiently small $\sigma > 0$, then
every sufficiently small $\gamma_1 > 0$, then every sufficiently large integer $r_1$ together with
every sufficiently small $\beta > 0$, then every sufficiently large integer $r_0$, and then every
sufficiently large $n$, the following holds.

Let $H$ be a linear hypergraph on a finite vertex set $V$ with $|V| = n$ in which every edge has
more than $r_1$ vertices. An edge $e$ is medium if $r_1 < |e| \le r_0$, huge if
$|e| \ge \beta n / 4$, and FPP-extremal if $\bigl| |e| - \sqrt n \bigr| \le \delta \sqrt n$. For a
colouring $c$ and a colour $i$, let $V_i$ be the set of vertices lying in some edge of $H$ of
colour $i$. Then (6.1:a) or (6.1:b) holds.

- (6.1:a) $H$ has a proper edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ using at
  most $(1 - \sigma) n$ colours on $H$ such that (i) no other edge of $H$ has the colour
  of a huge edge, (ii) there is a set $C_{\mathrm{med}} \subseteq [n]$ with
  $|C_{\mathrm{med}}| \le \gamma_1 n$ containing the colour of every medium edge and with
  $|V_i| \le \gamma_1 n$ for every $i \in C_{\mathrm{med}}$, and (iii) $|V_i| \le \beta n$ for
  every colour $i \notin C_{\mathrm{med}}$ assigned to no huge edge.
- (6.1:b) The FPP-extremal edges $H_{\mathrm{ex}}$ have normalised volume
  $\sum_{e \in H_{\mathrm{ex}}} \binom{|e|}{2} / \binom{n}{2} \ge 1 - \delta$, and $H$ has a
  proper edge colouring $c$ with colours in $[n]$ such that (i) $|V_{c(e)}| \le \delta n$ for
  every huge edge $e$, (ii) there is a set $C_{\mathrm{med}} \subseteq [n]$ with
  $|C_{\mathrm{med}}| \le \gamma_2 n$ containing the colour of every medium edge and with
  $|V_i| \le \gamma_1 n$ for every $i \in C_{\mathrm{med}}$, and (iii) $|V_i| \le \beta n$ for
  every colour $i \notin C_{\mathrm{med}}$ assigned to no huge edge.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 6.1)][kang2023efl]. -/
def Thm61Statement : Prop :=
  ∀ᶠ γ₂ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ σ in 𝓝[>] (0 : ℝ),
  ∀ᶠ γ₁ in 𝓝[>] (0 : ℝ), ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ r₀ in atTop,
  ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, q.1 < e.card) →
    (∃ c, IsTypeAColoring H q.1 r₀ q.2 γ₁ σ c) ∨ ∃ c, IsTypeBColoring H q.1 r₀ q.2 γ₁ δ γ₂ c

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 6.2** (reordering lemma). Let $\tau, K$ be reals with
$0 < \tau < 1$, $K \ge 1$ and $\lambda := 1 - \tau - 7\tau^{1/4}/K > 0$, and put
$\mu := 1 + 3\tau^{1/4}K^4$. There is $R$ such that for every integer $r_1 \ge R$ the
following holds. Let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V|$ in
which every edge has at least $r_1$ vertices. Then there is a linear order $\preceq$ of the edges
of $H$ (given by a rank function injective on $H$) such that, writing $d^{\preceq}(e)$ for the
number of edges $f \in H$ with $f \ne e$, $f \cap e \ne \emptyset$ and $f \prec e$, one or more
of the following hold.

- (6.2:a) $d^{\preceq}(e) \le (1 - \tau) n$ for every $e \in H$.
- (6.2:b) There is $e^* \in H$ such that the set
  $W = \{f \in H : f \preceq e^*,\ |f| \le \mu |e^*|\}$ satisfies (W1) $|e| \le \mu |f|$ for all
  $e, f \in W$; (W2) $\mathrm{vol}(W) \ge \lambda^2 / \mu$, where
  $\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} / \binom{n}{2}$ (and $x/0 = 0$); (O1)
  $d^{\preceq}(f) \le (1 - \tau) n$ for every $f \in H$ with $e^* \prec f$; and (O2) $|e| \le |f|$
  whenever $f \preceq e \preceq e^*$.

The paper's hierarchy is $0 < 1/r_1 \ll \tau, 1/K$. It asserts only the existence of some
$W \subseteq H$ with last edge $e^*$ satisfying (W1), (W2), (O1) and (O2); the explicit $W$ above
is the one its proof constructs, so this form implies the paper's.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 6.2)][kang2023efl]. -/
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

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 6.3.** Let $\alpha_1, \alpha_2, \tau \ge 0$ be
reals and let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V|$ in which every
edge has at least $1 + \alpha_2$ vertices. Let $e \in H$ with $r = |e| > 1 + \alpha_2$, let $N_H(e)$
be the set of edges $f \in H$ with $f \ne e$ and $f \cap e \ne \emptyset$, and let

$$m_1 = |\{f \in N_H(e) : |f| \ge (1 + \alpha_1) r\}|, \qquad
m_2 = |\{f \in N_H(e) : r/(1 + \alpha_2) \le |f| < (1 + \alpha_1) r\}|.$$

Then

(i) $(1 + \alpha_1) m_1 + m_2/(1 + \alpha_2) \le n + (1 + \alpha_2) n / (r - 1 - \alpha_2)$, and

(ii) if $m_1 + m_2 \ge (1 - \tau) n$ and $\alpha_1 > 0$, then
$m_1 \le \bigl(\tau + (1 + \alpha_2)(1 + \alpha_2 r)/(r - 1 - \alpha_2)\bigr) \, n / \alpha_1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 6.3)][kang2023efl]. -/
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

/-- **Molloy–Reed theorem with constants $c$ and $k$** (Kang–Kelly–Kühn–Methuku–Osthus,
Theorem 6.4). Let $c$ be a real and $k$ a natural number. The statement: for every real $\zeta \in
(0, 1]$ there is $\Delta_0$ such that for every integer $\Delta \ge \Delta_0$, every finite simple
graph $G$ with maximum degree at most $\Delta$ in which, for every vertex $v$, the neighbourhood
$N(v)$ spans at most $(1 - \zeta) \binom{\Delta}{2}$ edges has a proper vertex colouring with
$\lfloor (1 - c \zeta^k) \Delta \rfloor$ colours. Theorem 6.4 of the paper (M. Molloy and B.
Reed, *Graph Colouring and the Probabilistic Method*, Theorem 10.5) is the case $c = e^{-6}$, $k =
1$, with $\chi(G) \le (1 - \zeta/e^6) \Delta$; the proof of Theorem 6.1 only needs some explicit
$c > 0$ and $k \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 6.4)][kang2023efl]. -/
def Thm64ConstStatement (c : ℝ) (k : ℕ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∀ᶠ Δ : ℕ in atTop,
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    G.maxDegree ≤ Δ →
    (∀ v, (((G.neighborFinset v).sym2.filter fun z => z ∈ G.edgeFinset).card : ℝ) ≤
      (1 - ζ) * (Δ.choose 2 : ℕ)) →
    G.Colorable ⌊(1 - c * ζ ^ k) * Δ⌋₊

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 6.8.** Let $\alpha > 0$ be real and $r \ge 1$ an
integer, and let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$ in
which every edge has at least $r + 1$ vertices.

(i) If $M_1, \dots, M_t \subseteq H$ are matchings (sets of pairwise disjoint edges) that are
pairwise disjoint as sets of edges and each cover at least $\alpha n$ vertices, then
$t \le n / (\alpha r)$.

(ii) If $\alpha < 1$ and $H$ admits a proper edge colouring with colours in
$[k] = \{0, \dots, k-1\}$, then $H$ has an $\alpha$-bounded proper edge colouring $c$ with
natural-number colours that uses at most $k + 2n/(\alpha^2 r)$ colours on $H$. Here a colouring
is $\alpha$-bounded if every colour is used on at most one edge of $H$ or the edges of $H$ of
that colour cover at most $\alpha n$ vertices.

The paper states (ii) with $\chi'(H)$ in place of $k$ and does not assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 6.8)][kang2023efl]. -/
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

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 6.9** (greedy colouring from lists). Let
$\alpha_1, \alpha_2 \in (0, 1)$ be reals. There is $r_0$ such that for every integer $r \ge r_0$
there is $n_0$ such that for every $n \ge n_0$ the following holds. Let $H$ be a linear
hypergraph on a finite vertex set $V$ with $|V| = n$ in which every edge has at least $r$
vertices, let $\preceq$ be a linear order of the edges of $H$ (given by a rank function injective
on $H$), and let $d^{\preceq}(e)$ be the number of edges $f \in H$ with $f \ne e$,
$f \cap e \ne \emptyset$ and $f \prec e$. Let $C(e)$ be finite lists of colours from a nonempty
set with $|C(e)| \ge d^{\preceq}(e) + \alpha_1 n$ for every $e \in H$. Then $H$ has a proper
edge colouring $\varphi$ with $\varphi(e) \in C(e)$ for every $e \in H$ that is
$\alpha_2$-bounded: every colour is used on at most one edge of $H$ or the edges of $H$ of
that colour cover at most $\alpha_2 n$ vertices. (The paper's hierarchy is
$0 < 1/n_0 \ll 1/r \ll \alpha_1, \alpha_2 < 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 6.9)][kang2023efl]. -/
def Prop69Statement : Prop :=
  ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ r in atTop, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (rk : Finset V → ℕ), IsLinear H → Set.InjOn rk H →
    (∀ e ∈ H, r ≤ e.card) → ∀ (κ : Type) [DecidableEq κ] [Nonempty κ]
    (L : Finset V → Finset κ), (∀ e ∈ H, (predDeg H rk e : ℝ) + α₁ * n ≤ ((L e).card : ℝ)) →
  ∃ c : Finset V → κ, IsProperEdgeColoring H c ∧ (∀ e ∈ H, c e ∈ L e) ∧
    IsBoundedColoring H c α₂

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 6.10.** Let $\gamma \in (0, 1)$ be real. There is
$r'$ such that for every integer $r_1 \ge r'$ there is $r''$ such that for every integer
$r_0 \ge r''$ there is $n_0$ such that for every $n \ge n_0$ the following holds. Every linear
hypergraph $H$ on a finite vertex set $V$ with $|V| = n$ in which every edge has between $r_1$
and $r_0$ vertices (inclusive) has a $\gamma$-bounded proper edge colouring, with natural-number
colours, that uses at most $\gamma n$ colours on $H$; $\gamma$-bounded means that every colour is
used on at most one edge of $H$ or the edges of $H$ of that colour cover at most $\gamma n$
vertices. (The paper's hierarchy is $0 < 1/n_0 \ll 1/r_0 \ll 1/r_1 \ll \gamma < 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 6.10)][kang2023efl]. -/
def Prop610Statement : Prop :=
  ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ r₁ in atTop, ∀ᶠ r₀ in atTop, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, r₁ ≤ e.card ∧ e.card ≤ r₀) →
  ∃ c : Finset V → ℕ, IsProperEdgeColoring H c ∧ IsBoundedColoring H c γ ∧
    ((H.image c).card : ℝ) ≤ γ * n

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
