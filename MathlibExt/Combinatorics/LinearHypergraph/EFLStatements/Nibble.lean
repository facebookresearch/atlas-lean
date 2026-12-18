/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# Statements for colouring small non-reservoir edges (Section 8)

`Prop`-valued statements of Lemmas 8.1–8.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698), numbered as in arXiv v2. A linear multi-hypergraph is an indexed family
`(E, s)`, a subhypergraph $H'$ is an index set `s' ⊆ s`, and `U = nearFullVerts E s ε`.
Spanning conditions $V(H') = V(H)$ hold automatically since all hypergraphs share the vertex
type. The logarithm is the natural logarithm.

## Main definitions

* `Lemma81Statement` (nibble lemma), `Lemma82Statement` (main colouring lemma),
  `Lemma83Statement` (leftover colouring lemma).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 8.1** (nibble lemma). With the paper's hierarchy
$0 < 1/n_0 \ll 1/r, \beta \ll \kappa, \gamma \ll 1$, that is, for all sufficiently small
$\kappa, \gamma > 0$ (jointly), then every sufficiently large integer $r$ together with every
sufficiently small $\beta > 0$, and then every sufficiently large $n$, the following holds for
every integer $D$ with $n^{1/2} \le D \le n$. Let $H$ be a linear multi-hypergraph
$H = (E_i)_{i \in s}$ on a finite vertex set $V$ (a family of subsets of $V$ indexed by a finite
set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$) with $|V| = n$, and let
$H' = (E_i)_{i \in s'}$ with $s' \subseteq s$ have edges of at most $r$ vertices and satisfy
$|d_{H'}(w) - D| \le \beta D$ for every vertex $w$, where $d_{H'}(w)$ is the number of
$i \in s'$ with $w \in E_i$. Let $\mathcal F_V$ be a family of subsets of $V$ and $\mathcal F_E$ a
set of subsets of $s'$, with $|\mathcal F_V|, |\mathcal F_E| \le n^{\log n}$ ($\log$ is the
natural logarithm). Let $M_1, \dots, M_D$ be edge-disjoint matchings in $H \setminus H'$ (with
indices in $s \setminus s'$) such that $|V(M_i)| \le \beta D$ for every $i$ and every edge of
$H'$ meets $V(M_i)$ for at most $\beta D$ indices $i$. Then there are edge-disjoint matchings
$N_1, \dots, N_D$ in $H$ such that

- (8.1.1) $M_i \subseteq N_i$ and $N_i \setminus M_i \subseteq s'$ for every $i$;
- (8.1.2) every $N_i$ is $(\gamma, \kappa)$-pseudorandom with respect to $\mathcal F_V$:
  $\bigl| |X \setminus V(N_i)| - \gamma |X| \bigr| \le \kappa n$ for every $X \in \mathcal F_V$;
- (8.1.3) $\bigl| F \setminus \bigcup_j N_j \bigr| \le \gamma |F| + \kappa \max(|F|, D)$ for every
  $F \in \mathcal F_E$.

A matching is a set of indices whose
edges are pairwise disjoint, $V(N)$ is the union of the edges of $N$, and matchings are
edge-disjoint when their index sets are pairwise disjoint.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 8.1)][kang2023efl]. -/
def Lemma81Statement : Prop :=
  ∀ᶠ κγ : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ rβ : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (n : ℝ) ^ (1 / 2 : ℝ) ≤ D → D ≤ n →
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s s' : Finset ι), IsLinearFam E s →
    s' ⊆ s → (∀ i ∈ s', (E i).card ≤ rβ.1) →
    (∀ w, |(mdegree E s' w : ℝ) - D| ≤ rβ.2 * D) →
  ∀ (FV : Finset (Finset V)) (FE : Finset (Finset ι)), (∀ F ∈ FE, F ⊆ s') →
    (FV.card : ℝ) ≤ (n : ℝ) ^ Real.log n → (FE.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
  ∀ M : Fin D → Finset ι, IsMatchingSystem E (s \ s') M →
    (∀ i, ((covered E (M i)).card : ℝ) ≤ rβ.2 * D) →
    (∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
      rβ.2 * D) →
  ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
    (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ s') ∧ (∀ i, IsPseudorandom E (N i) FV κγ.2 κγ.1) ∧
    ∀ F ∈ FE, ((F \ univ.biUnion N).card : ℝ) ≤
      κγ.2 * F.card + κγ.1 * max (F.card : ℝ) D

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 8.2** (main colouring lemma). With the paper's hierarchy
$0 < 1/n_0 \ll 1/r, \xi, \beta \ll \gamma \ll \varepsilon, \rho \ll 1$, that is, for all
sufficiently small $\varepsilon, \rho > 0$ (jointly), then every sufficiently small
$\gamma > 0$, then every sufficiently large integer $r$ together with all sufficiently small
$\xi, \beta > 0$, and then every sufficiently large $n$, the following holds for every integer
$D$ with $n^{2/3} \le D \le n$. Let $H$ be a linear multi-hypergraph
$H = (E_i)_{i \in s}$ on a finite vertex set $V$ (a family of subsets of $V$ indexed by a finite
set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$) with $|V| = n$, and assume:

- (C1) $S \subseteq U$, with $|S| \ge D + \gamma n$ if $|U| > (1 - 2\varepsilon) n$;
- (C2) $R \subseteq G$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for some family
  $\mathcal V$ of vertex sets with $U, V \in \mathcal V$;
- (C3) $H' = (E_i)_{i \in s'}$ with $s' \subseteq s$ has no edge in $R$, has edges of at most $r$
  vertices, and satisfies $|d_{H'}(w) - D| \le \beta D$ for every vertex $w$, where $d_{H'}(w)$
  is the number of $i \in s'$ with $w \in E_i$;
- (C4) $M_1, \dots, M_D$ are edge-disjoint matchings with indices in $s \setminus s'$ and no edge
  in $R$, such that $|V(M_i)| \le \beta D$ for every $i$ and every edge of $H'$ meets $V(M_i)$
  for at most $\beta D$ indices $i$.

Then there are edge-disjoint matchings $N_1, \dots, N_D$ in $H$ such that

- (8.2.1) $M_i \subseteq N_i$, and every index of $N_i \setminus M_i$ lies in $s'$ or has its edge
  in $R$;
- (8.2.2) for every vertex $w$, at most $\gamma D$ indices $j \in \bigcup_k N_k$ have
  $E_j \in R$ and $w \in E_j$, and at most $\gamma D$ indices $j \in s'$ with $w \in E_j$ lie
  outside $\bigcup_k N_k$;
- (8.2.3) $N_1, \dots, N_D$ have perfect coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$, and
  nearly-perfect coverage of $U$ with defects in $S$ if $|U| > (1 - 2\varepsilon) n$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$. A matching is a set of indices
whose edges are pairwise disjoint, $V(N)$ is the union of the edges of $N$, and matchings are
edge-disjoint when their index sets are pairwise disjoint. A set $R$ of two-element sets is a
$(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of vertex sets
(Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$, $\bigl|
|N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and $\bigl| |N_R(v) \setminus X| -
\rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where $N_R(v) = \{u : \{u, v\} \in R\}$; and for
all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \,
e_{G'}(S, T) + \xi |S| |T|$, where $e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with
$\{x, y\} \in F$. Matchings $N'_1, \dots, N'_k$ have perfect coverage of $U$ if each covers $U$, and
nearly-perfect coverage of $U$ with defects in $S$ if every vertex of $U$ is missed by at most one
$N'_i$ and each $N'_i$ misses at most one vertex of $U$, which then lies in $S$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 8.2)][kang2023efl]. -/
def Lemma82Statement : Prop :=
  ∀ᶠ ερ : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ p : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (n : ℝ) ^ (2 / 3 : ℝ) ≤ D → D ≤ n →
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
  ∀ S : Finset V, S ⊆ nearFullVerts E s ερ.1 →
    ((1 - 2 * ερ.1) * n < (nearFullVerts E s ερ.1).card → D + γ * n ≤ (S.card : ℝ)) →
  ∀ (R 𝒱 : Finset (Finset V)), R ⊆ twoEdges E s → nearFullVerts E s ερ.1 ∈ 𝒱 → univ ∈ 𝒱 →
    IsAbsorber E s 𝒱 R ερ.2 γ p.2.1 ερ.1 →
  ∀ s' : Finset ι, s' ⊆ s → (∀ i ∈ s', E i ∉ R ∧ (E i).card ≤ p.1) →
    (∀ w, |(mdegree E s' w : ℝ) - D| ≤ p.2.2 * D) →
  ∀ M : Fin D → Finset ι, IsMatchingSystem E (s \ s') M → (∀ i, ∀ j ∈ M i, E j ∉ R) →
    (∀ i, ((covered E (M i)).card : ℝ) ≤ p.2.2 * D) →
    (∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
      p.2.2 * D) →
  ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
    (∀ i, M i ⊆ N i ∧ ∀ j ∈ N i \ M i, j ∈ s' ∨ E j ∈ R) ∧
    (∀ w, (((univ.biUnion N).filter fun j => E j ∈ R ∧ w ∈ E j).card : ℝ) ≤ γ * D ∧
      (((s'.filter fun j => w ∈ E j) \ univ.biUnion N).card : ℝ) ≤ γ * D) ∧
    (((nearFullVerts E s ερ.1).card : ℝ) ≤ (1 - 2 * ερ.1) * n →
      PerfectCoverage E N (nearFullVerts E s ερ.1)) ∧
    ((1 - 2 * ερ.1) * n < (nearFullVerts E s ερ.1).card →
      NearlyPerfectCoverage E N (nearFullVerts E s ερ.1) S)

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 8.3** (leftover colouring lemma). With the paper's
hierarchy $0 < 1/n_0 \ll 1/r, \xi \ll \gamma \ll \rho, \varepsilon \ll 1$, that is, for all
sufficiently small $\rho, \varepsilon > 0$ (jointly), then every sufficiently small $\gamma > 0$,
then every sufficiently large integer $r$ together with every sufficiently small $\xi > 0$, and then
every sufficiently large $n$, the following holds for every integer $D$ with $n^{2/3} \le D \le n$.
Let $H$ be a linear hypergraph on a finite vertex set $V$ with $|V| = n$, and assume:

- (L1) $C$ is a finite set of colours with $\gamma D / 2 \le |C| \le \gamma D$;
- (L2) $M_c$ ($c \in C$) are matchings in $H$ (sets of pairwise disjoint edges), pairwise
  disjoint as sets of edges, with $|V(M_c)| \le \gamma n / 2$ for every $c$;
- (L3) $R \subseteq G \setminus \bigcup_c M_c$ is a $(\rho, 10\gamma, \xi, \varepsilon)$-absorber
  for $\{V, U\}$;
- (L4) $H_{\mathrm{rem}} \subseteq H \setminus (R \cup \bigcup_c M_c)$ has maximum degree at most
  $\gamma^2 D / 20$, its edges have at most $r$ vertices, and each of its edges meets $V(M_c)$
  for at most $\gamma^2 D / 100$ colours $c$;
- (L5) $S \subseteq U$, with $|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$.

Then there are matchings $N_c \supseteq M_c$ ($c \in C$) in $H$, pairwise disjoint as sets of
edges, with $H_{\mathrm{rem}} \subseteq \bigcup_c (N_c \setminus M_c) \subseteq
H_{\mathrm{rem}} \cup R$, having perfect coverage of $U$ if $|U| \le (1 - 10\varepsilon) n$ and
nearly-perfect coverage of $U$ with defects in $S$ if $|U| > (1 - 10\varepsilon) n$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$, and $V(M)$ is the union of the
edges of $M$. A set $R$ of two-element sets is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a
family $\mathcal V$ of vertex sets (Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal
V$ and every vertex $v$, $\bigl| |N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and
$\bigl| |N_R(v) \setminus X| - \rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where $N_R(v) =
\{u : \{u, v\} \in R\}$; and for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, $e_{G'
\cap R}(S, T) \le \rho \, e_{G'}(S, T) + \xi |S| |T|$, where $e_F(S, T)$ is the number of pairs $(x,
y) \in S \times T$ with $\{x, y\} \in F$. Matchings $N'_1, \dots, N'_k$ have perfect coverage of $U$
if each covers $U$, and nearly-perfect coverage of $U$ with defects in $S$ if every vertex of $U$ is
missed by at most one $N'_i$ and each $N'_i$ misses at most one vertex of $U$, which then lies in
$S$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 8.3)][kang2023efl]. -/
def Lemma83Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ rξ : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ D : ℕ, (n : ℝ) ^ (2 / 3 : ℝ) ≤ D → D ≤ n →
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ (C : Type) [Fintype C] [DecidableEq C], γ * D / 2 ≤ (Fintype.card C : ℝ) →
    (Fintype.card C : ℝ) ≤ γ * D →
  ∀ M : C → Finset (Finset V), IsMatchingSystem id H M →
    (∀ c, ((covered id (M c)).card : ℝ) ≤ γ * n / 2) →
  ∀ R : Finset (Finset V), R ⊆ twoEdges id H \ univ.biUnion M →
    IsAbsorber id H {univ, nearFullVerts id H ρε.2} R ρε.1 (10 * γ) rξ.2 ρε.2 →
  ∀ Hrem : Finset (Finset V), Hrem ⊆ H \ (R ∪ univ.biUnion M) →
    (∀ v, (degree Hrem v : ℝ) ≤ γ ^ 2 * D / 20) → (∀ e ∈ Hrem, e.card ≤ rξ.1) →
    (∀ e ∈ Hrem, ((univ.filter fun c => (e ∩ covered id (M c)).Nonempty).card : ℝ) ≤
      γ ^ 2 * D / 100) →
  ∀ S : Finset V, S ⊆ nearFullVerts id H ρε.2 →
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      (γ + ρε.2) * n < (S.card : ℝ)) →
  ∃ N : C → Finset (Finset V), IsMatchingSystem id H N ∧ (∀ c, M c ⊆ N c) ∧
    Hrem ⊆ univ.biUnion (fun c => N c \ M c) ∧ univ.biUnion (fun c => N c \ M c) ⊆ Hrem ∪ R ∧
    (((nearFullVerts id H ρε.2).card : ℝ) ≤ (1 - 10 * ρε.2) * n →
      PerfectCoverage id N (nearFullVerts id H ρε.2)) ∧
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      NearlyPerfectCoverage id N (nearFullVerts id H ρε.2) S)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
