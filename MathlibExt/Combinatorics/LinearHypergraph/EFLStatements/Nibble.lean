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

/-- **Lemma 8.1 (nibble lemma).** For constants
$0 < 1/n_0 \ll 1/r, \beta \ll \kappa, \gamma \ll 1$, $n \ge n_0$ and an integer
$D \in [n^{1/2}, n]$: let $H$ be a linear multi-hypergraph on $n$ vertices, $H' \subseteq H$
with edges of at most $r$ vertices and $d_{H'}(w) = (1 \pm \beta) D$ for every $w$,
$\mathcal F_V$ and $\mathcal F_E$ families of vertex sets and of subsets of $E(H')$ with
$|\mathcal F_V|, |\mathcal F_E| \le n^{\log n}$, and $M_1, \dots, M_D \subseteq H \setminus H'$
pairwise edge-disjoint matchings with $|V(M_i)| \le \beta D$ such that every edge of $H'$
meets $V(M_i)$ for at most $\beta D$ indices $i$. Then there are pairwise edge-disjoint
matchings $N_1, \dots, N_D$ in $H$ with (8.1.1) $N_i \supseteq M_i$ and
$N_i \setminus M_i \subseteq H'$, (8.1.2) each $N_i$ $(\gamma, \kappa)$-pseudorandom with
respect to $\mathcal F_V$, and (8.1.3) $|F \setminus \bigcup_j N_j| \le \gamma |F| +
\kappa \max(|F|, D)$ for every $F \in \mathcal F_E$. -/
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

/-- **Lemma 8.2 (main colouring lemma).** For constants
$0 < 1/n_0 \ll 1/r, \xi, \beta \ll \gamma \ll \varepsilon, \rho \ll 1$, $n \ge n_0$ and an
integer $D \in [n^{2/3}, n]$: let $H$ be a linear multi-hypergraph on $n$ vertices and
(C1) $S \subseteq U$ with $|S| \ge D + \gamma n$ if $|U| > (1 - 2\varepsilon) n$, (C2)
$R \subseteq E(G)$ a $(\rho, \gamma, \xi, \varepsilon)$-absorber for some $\mathcal V$ with
$U, V(H) \in \mathcal V$, (C3) $H' \subseteq H \setminus R$ with edges of at most $r$
vertices and $d_{H'}(w) = (1 \pm \beta) D$ for every $w$, (C4) $M_1, \dots, M_D$
edge-disjoint matchings in $H \setminus (H' \cup R)$ with $|V(M_i)| \le \beta D$ such that
every edge of $H'$ meets $V(M_i)$ for at most $\beta D$ indices $i$. Then there are
edge-disjoint matchings $N_1, \dots, N_D$ in $H$ with (8.2.1) $N_i \supseteq M_i$ and
$N_i \setminus M_i \subseteq H' \cup R$, (8.2.2) $|E_R(w) \cap \bigcup_k N_k| \le \gamma D$
and $|E_{H'}(w) \setminus \bigcup_k N_k| \le \gamma D$ for every $w$, and (8.2.3) perfect
coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$, nearly-perfect coverage of $U$ with defects
in $S$ otherwise. -/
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

/-- **Lemma 8.3 (leftover colouring lemma).** For constants
$0 < 1/n_0 \ll 1/r, \xi \ll \gamma \ll \rho, \varepsilon \ll 1$, $n \ge n_0$ and an integer
$D \in [n^{2/3}, n]$: let $H$ be a linear hypergraph on $n$ vertices and (L1) $C$ a set of
colours with $\gamma D/2 \le |C| \le \gamma D$, (L2) $M_c$ ($c \in C$) pairwise edge-disjoint
matchings in $H$ with $|V(M_c)| \le \gamma n/2$, (L3) $R \subseteq E(G) \setminus
\bigcup_c M_c$ a $(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\{V(H), U\}$, (L4)
$H_{\mathrm{rem}} \subseteq H \setminus (R \cup \bigcup_c M_c)$ with
$\Delta(H_{\mathrm{rem}}) \le \gamma^2 D/20$ whose edges have at most $r$ vertices and meet
$V(M_c)$ for at most $\gamma^2 D/100$ colours $c$, (L5) $S \subseteq U$ with
$|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$. Then there are pairwise
edge-disjoint matchings $N_c \supseteq M_c$ with $H_{\mathrm{rem}} \subseteq
\bigcup_c (N_c \setminus M_c) \subseteq H_{\mathrm{rem}} \cup R$, having perfect coverage of
$U$ if $|U| \le (1 - 10\varepsilon) n$ and nearly-perfect coverage of $U$ with defects in $S$
otherwise. -/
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
