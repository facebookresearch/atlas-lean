/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Statements of the tools of the Erdős–Faber–Lovász proof (Section 4 and (2.2))

`Prop`-valued statements of the results of Section 4 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. Other modules take them as
hypotheses and prove them separately.

## Encoding of the constant hierarchies

The paper's "$0 < a \ll b$" means that the result holds for all $a \le f(b)$ for some
function $f$. A constant group followed by "$\ll 1$" is quantified by
`∀ᶠ x in 𝓝[>] 0` (for a real constant) or `∀ᶠ r in atTop` (for a constant written $1/r$),
comma groups use product filters, constants are bound from right to left, and a group followed
by "$< 1$" or "$\le 1$" is quantified universally. The number of vertices comes last as
`∀ᶠ n in atTop, ∀ V, Fintype.card V = n → …`. The logarithm is the natural logarithm.

## Main definitions

* `Eq22Statement` ((2.2)), with its proof `eq22`.
* `Cor43Statement`, `Lemma44Statement`, `Lemma44ExactStatement`, `Thm45Statement` (Vizing),
  `Thm46wStatement` (Kahn's theorem in the case $D \ge \sqrt n$).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Kang–Kelly–Kühn–Methuku–Osthus, inequality (2.2).** For every real $\alpha \in (0, 1)$ there
is $n_0$ such that for every $n \ge n_0$: if $H$ is a linear hypergraph on a finite vertex set $V$
with $|V| = n$ (any two distinct edges share at most one vertex), then at most $2/\alpha$ edges $e
\in H$ satisfy $|e| \ge \alpha n$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (equation (2.2))][kang2023efl]. -/
def Eq22Statement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H →
    ((H.filter fun e => α * (n : ℝ) ≤ (e.card : ℝ)).card : ℝ) ≤ 2 / α

/-- **Kang–Kelly–Kühn–Methuku–Osthus, inequality (2.2).** For every real $\alpha \in (0, 1)$ there
is $n_0$ such that for every $n \ge n_0$: if $H$ is a linear hypergraph on a finite vertex set $V$
with $|V| = n$ (any two distinct edges share at most one vertex), then at most $2/\alpha$ edges $e
\in H$ satisfy $|e| \ge \alpha n$. The proof shows that $n \ge (2 + \alpha)/\alpha^2$ suffices.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (equation (2.2))][kang2023efl]. -/
theorem eq22 : Eq22Statement := by
  intro α hα
  filter_upwards [eventually_ge_atTop ⌈(2 + α) / α ^ 2⌉₊] with n hn V _ _ hV H hH
  subst hV
  apply hH.card_filter_le_two_div hα.1
  have hα2 : 0 < α ^ 2 := pow_pos hα.1 2
  have h1 : (2 + α) / α ^ 2 ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hα2] at h1
  linarith

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Corollary 4.3** (sparsified pseudorandom matching). Let
$r \ge 2$ be an integer and $\kappa, \gamma \in (0, 1)$ real. There is $n_0$ such that for every
$n \ge n_0$ the following holds. Let $H$ be an $r$-uniform linear hypergraph on a finite vertex
set $V$ with $|V| = n$, and let $D \ge n^{1/100}$ be a real number such that every vertex $v$
has degree $d_H(v) = (1 \pm \kappa) D$, that is, $|d_H(v) - D| \le \kappa D$. Let $\mathcal F$
be a family of subsets of $V$ with $|\mathcal F| \le n^{2 \log n}$, where $\log$ is the natural
logarithm. Then $H$ has a matching $M$ (a set of pairwise disjoint edges) such that every
$S \in \mathcal F$ with $|S| \ge D^{1/20}$ satisfies
$\bigl| |S \setminus V(M)| - \gamma |S| \bigr| \le 4 \kappa |S|$, where $V(M)$ is the union of the
edges of $M$. (The paper's hierarchy is $0 < 1/n_0 \ll 1/r, \kappa, \gamma < 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Corollary 4.3)][kang2023efl]. -/
def Cor43Statement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (D : ℝ), IsLinear H → (∀ e ∈ H, e.card = r) →
    (n : ℝ) ^ (1 / 100 : ℝ) ≤ D → (∀ v, |(degree H v : ℝ) - D| ≤ κ * D) →
  ∀ F : Finset (Finset V), (F.card : ℝ) ≤ (n : ℝ) ^ (2 * Real.log n) →
  ∃ M ⊆ H, (M : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ S ∈ F, D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) →
      |((S \ M.biUnion id).card : ℝ) - γ * S.card| ≤ 4 * κ * S.card

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 4.4** (embedding into an almost regular
uniform hypergraph). Let $r \ge 3$ be an integer. There are $N_0 \in \mathbb N$
and reals $C_0, D_0$ for which the following holds for every integer $N \ge N_0$ and all reals
$C \ge C_0$ and $D \ge D_0$. Let $V$ be a finite set with $|V| = N$ and let $H = (E_i)_{i \in s}$
be a linear multi-hypergraph on $V$: a family of subsets of $V$ indexed by a finite set $s$ with
$|E_i \cap E_j| \le 1$ for all distinct $i, j \in s$. Assume $1 \le |E_i| \le r$ for every
$i \in s$ and $d_H(v) \le D$ for every $v \in V$, where $d_H(v)$ is the number of $i \in s$ with
$v \in E_i$. Then there are a finite set $W$, an injection $\phi : V \to W$, an $r$-uniform
linear hypergraph $H_{\mathrm{unif}}$ on $W$ and a map $i \mapsto \mathrm{tr}(i)$, injective on
$s$, with $\mathrm{tr}(i) \in H_{\mathrm{unif}}$ and $\mathrm{tr}(i) \cap \phi(V) = \phi(E_i)$
for every $i \in s$, such that:

- (4.4.1) every edge of $H_{\mathrm{unif}}$ that is not $\mathrm{tr}(i)$ for any $i \in s$
  contains at most one vertex of $\phi(V)$;
- (4.4.2) $D - C \le d_{H_{\mathrm{unif}}}(w) \le D$ for every $w \in W$, and
  $d_{H_{\mathrm{unif}}}(\phi(v)) = d_H(v)$ for every $v \in V$ with $d_H(v) \ge D - C$;
- (4.4.3) $|W| \le r (r - 1)^2 D^3 N$.

The paper allows arbitrary edges, with the hierarchy $0 < 1/N_0, 1/D_0, 1/C_0 \ll 1/r \le 1/3$,
and asks in (4.4.1) for $H \subseteq H_{\mathrm{unif}}|_{V(H)}$ with every edge of
$H_{\mathrm{unif}}|_{V(H)} \setminus H$ a single vertex; here the edges of $H$ are nonempty.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 4.4)][kang2023efl]. -/
def Lemma44Statement : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ᶠ p : ℕ × ℝ × ℝ in atTop ×ˢ atTop ×ˢ atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = p.1 →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
    (∀ i ∈ s, (E i).Nonempty ∧ (E i).card ≤ r) → (∀ v, (mdegree E s v : ℝ) ≤ p.2.2) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W) (Hu : Finset (Finset W))
    (tr : ι → Finset W),
    IsLinear Hu ∧ (∀ e ∈ Hu, e.card = r) ∧
    Set.InjOn tr s ∧ (∀ i ∈ s, tr i ∈ Hu ∧ ∀ v, v ∈ E i ↔ emb v ∈ tr i) ∧
    (∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ (univ.filter fun v => emb v ∈ e).card ≤ 1) ∧
    (∀ w, p.2.2 - p.2.1 ≤ (degree Hu w : ℝ) ∧ (degree Hu w : ℝ) ≤ p.2.2) ∧
    (∀ v, p.2.2 - p.2.1 ≤ (mdegree E s v : ℝ) → degree Hu (emb v) = mdegree E s v) ∧
    (Fintype.card W : ℝ) ≤ r * (r - 1) ^ 2 * p.2.2 ^ 3 * p.1

/-- **Embedding into an exactly regular uniform hypergraph** (Kang–Kelly–Kühn–Methuku–Osthus,
Lemma 4.4, exact-degree variant). Let $r \ge 2$ and $D \ge 1$ be integers, let $V$ be a finite set
with $N = |V|$, and let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on $V$ (a family of
subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$)
such that $1 \le |E_i| \le r$ for every $i \in s$ and every vertex lies in at most $D$ of the edges
$E_i$. Then there are a finite set $W$, an injection $\phi : V \to W$, an $r$-uniform linear
hypergraph $H_{\mathrm{unif}}$ on $W$ in which every vertex has degree exactly $D$, and a map $i
\mapsto \mathrm{tr}(i)$, injective on $s$, with $\mathrm{tr}(i) \in H_{\mathrm{unif}}$ and
$\mathrm{tr}(i) \cap \phi(V) = \phi(E_i)$ for every $i \in s$, such that every edge of
$H_{\mathrm{unif}}$ that is not $\mathrm{tr}(i)$ for any $i \in s$ contains at most one vertex of
$\phi(V)$, and $|W| \le 4 r^2 D^2 (N + r N D)$. No largeness of $N$ or $D$ is assumed.

This is not the paper's statement: the degrees in $H_{\mathrm{unif}}$ are exactly $D$ rather
than in $[D - C, D]$, there is no clause on the vertices with $d_H(v) \ge D - C$, and the bound
on $|W|$ differs. The paper applies Lemma 4.4 only in the proof of Lemma 8.1.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 4.4)][kang2023efl]. -/
def Lemma44ExactStatement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ D : ℕ, 1 ≤ D →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type) [DecidableEq ι] (E : ι → Finset V)
    (s : Finset ι), IsLinearFam E s → (∀ i ∈ s, 1 ≤ (E i).card ∧ (E i).card ≤ r) →
    (∀ v, mdegree E s v ≤ D) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W) (Hu : Finset (Finset W))
    (tr : ι → Finset W),
    IsLinear Hu ∧ (∀ e ∈ Hu, e.card = r) ∧ (∀ w, degree Hu w = D) ∧ Set.InjOn tr s ∧
    (∀ i ∈ s, tr i ∈ Hu ∧ ∀ v, v ∈ E i ↔ emb v ∈ tr i) ∧
    (∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ (univ.filter fun v => emb v ∈ e).card ≤ 1) ∧
    (Fintype.card W : ℝ) ≤ 4 * r ^ 2 * D ^ 2 * (Fintype.card V + r * Fintype.card V * D)

/-- **Vizing's theorem** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 4.5). Let $G$ be a graph on
a finite vertex set $V$, given as a set of two-element subsets of $V$, and let $D \in \mathbb N$
with $d_G(v) \le D$ for every vertex $v$. Then $G$ admits a proper edge colouring with colours in
$[D + 1] = \{0, \dots, D\}$ (distinct edges sharing a vertex get distinct colours). If
moreover $D > 0$ and at most two vertices $v$ have $d_G(v) = D$, then $G$ admits a proper edge
colouring with colours in $[D] = \{0, \dots, D - 1\}$.

The paper states the second part without $D > 0$. A colouring here assigns a colour to every
subset of $V$, so none takes values in $[0] = \emptyset$; the paper applies the second part only
with $D > 0$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 4.5)][kang2023efl]. -/
def Thm45Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)), (∀ e ∈ G, e.card = 2) →
  ∀ D : ℕ, (∀ v, degree G v ≤ D) →
    EdgeColorable G (D + 1) ∧ (0 < D → (univ.filter fun v => degree G v = D).card ≤ 2 →
      EdgeColorable G D)

/-- **Kahn's theorem for $D \ge \sqrt n$** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 4.6, weakened).
Let $\alpha \in (0, 1)$ be real and $r \ge 2$ an integer. There is $n_0$ such that for every $n \ge
n_0$ the following holds. Let $H$ be a linear hypergraph on a finite vertex set $V$ with $|V| = n$
whose edges have at most $r$ vertices, and let $D$ be an integer with $D \ge \sqrt n$ and $d_H(v)
\le D$ for every vertex $v$. Let $C$ be a finite set of colours with $|C| \ge (1 + \alpha) D$, and
for each edge $e \in H$ let $C(e) \subseteq C$ with $|C(e)| \le \alpha D / 2$. Then $H$ has a proper
edge colouring $\varphi$ with colours in $C$ (distinct edges sharing a vertex get distinct colours)
such that $\varphi(e) \notin C(e)$ for every $e \in H$.

Theorem 4.6 of the paper (after Kahn) assumes only that $D$ is sufficiently large in terms of
$\alpha$ and $r$; the case $D \ge \sqrt n$ is the only one used in the proof
(Proposition 6.10 and Lemma 8.3).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 4.6)][kang2023efl]. -/
def Thm46wStatement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ, 2 ≤ r → ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (D : ℕ), IsLinear H → (∀ e ∈ H, e.card ≤ r) →
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ D → (∀ v, degree H v ≤ D) →
  ∀ (C : Type) [Fintype C] [DecidableEq C], (1 + α) * D ≤ (Fintype.card C : ℝ) →
  ∀ forb : Finset V → Finset C, (∀ e ∈ H, ((forb e).card : ℝ) ≤ α * D / 2) →
  ∃ φ : Finset V → C, IsProperEdgeColoring H φ ∧ ∀ e ∈ H, φ e ∉ forb e

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
