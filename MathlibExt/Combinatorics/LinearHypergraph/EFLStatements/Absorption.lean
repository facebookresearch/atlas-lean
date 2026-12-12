/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# Statements for vertex absorption (Section 7)

`Prop`-valued statements of the results of Section 7 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. A linear multi-hypergraph is an
indexed family `(E, s)`, `U = nearFullVerts E s ε` and `G' = nearFullGraph E s ε`. The
hierarchy $0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$ binds
$(\rho, \varepsilon)$ jointly by a product filter, then $\gamma$, $\kappa$, $\xi$ and $n$.

## Main definitions

* `Obs73Statement`, `Lemma76Statement`, `Lemma77Statement`, `Obs78Statement`,
  `Obs79Statement`, `Lemma711Statement`, `Lemma712Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Observation 7.3 (robustness of absorbers).** Let $\xi, \gamma, \rho, \varepsilon \in
(0, 1)$, $H$ a linear multi-hypergraph and $R$ a $(\rho, \gamma, \xi, \varepsilon)$-absorber
for $\mathcal V$. Then $R$ is a $(\rho, \gamma', \xi, \varepsilon)$-absorber for
$\gamma < \gamma' < 1$, and every $R' \subseteq R$ with $\Delta(R - R') \le \alpha n$ is a
$(\rho, \gamma + \alpha, \xi, \varepsilon)$-absorber for $\mathcal V$. -/
def Obs73Statement : Prop :=
  ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type)
    (E : ι → Finset V) (s : Finset ι) (𝒱 R : Finset (Finset V)), IsLinearFam E s →
    IsAbsorber E s 𝒱 R ρ γ ξ ε →
    (∀ γ', γ < γ' → γ' < 1 → IsAbsorber E s 𝒱 R ρ γ' ξ ε) ∧
    ∀ (α : ℝ) (R' : Finset (Finset V)), R' ⊆ R →
      (∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) →
      IsAbsorber E s 𝒱 R' ρ (γ + α) ξ ε

/-- **Lemma 7.6 (absorption when $U$ is small).** For constants
$0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$ and $n \ge n_0$: let
$H$ be a linear multi-hypergraph on $n$ vertices, $R \subseteq E(G)$, $k \le \kappa n$, and
$N_1, \dots, N_k$ edge-disjoint matchings such that each $(H, N_i, R, \emptyset)$ is
absorbable by pseudorandomness. If $|U| \le n/100$, there are edge-disjoint matchings
$N_i' \supseteq N_i$ with $N_i' \setminus N_i \subseteq R$ having perfect coverage of $U$. -/
def Lemma76Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
  ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
  ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
    (∀ i, AbsorbableByPseudorandomness E s (N i) R ∅ ρε.1 ρε.2 γ κ ξ) →
    ((nearFullVerts E s ρε.2).card : ℝ) ≤ n / 100 →
  ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
    (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
    PerfectCoverage E N' (nearFullVerts E s ρε.2)

/-- **Lemma 7.7 (absorption when $U$ is large).** For constants
$0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$ and $n \ge n_0$: let
$H$ be a linear multi-hypergraph on $n$ vertices, $R \subseteq E(G)$, $k \le \kappa n$,
$S \subseteq U$ with $|S| \ge \gamma n$ if $|U| > (1 - 2\varepsilon) n$, and
$N_1, \dots, N_k$ edge-disjoint matchings such that each $(H, N_i, R, S)$ is absorbable by
pseudorandomness. If $|U| \ge n/100$, there are edge-disjoint matchings $N_i' \supseteq N_i$
with $N_i' \setminus N_i \subseteq R$ having perfect coverage of $U$ if
$|U| \le (1 - 2\varepsilon) n$, and nearly-perfect coverage of $U$ with defects in $S$
otherwise. -/
def Lemma77Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
  ∀ R : Finset (Finset V), R ⊆ twoEdges E s →
  ∀ S : Finset V, S ⊆ nearFullVerts E s ρε.2 →
    ((1 - 2 * ρε.2) * n < (nearFullVerts E s ρε.2).card → γ * n ≤ (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ κ * n → ∀ N : Fin k → Finset ι, IsMatchingSystem E s N →
    (∀ i, AbsorbableByPseudorandomness E s (N i) R S ρε.1 ρε.2 γ κ ξ) →
    (n : ℝ) / 100 ≤ (nearFullVerts E s ρε.2).card →
  ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
    (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
    (((nearFullVerts E s ρε.2).card : ℝ) ≤ (1 - 2 * ρε.2) * n →
      PerfectCoverage E N' (nearFullVerts E s ρε.2)) ∧
    ((1 - 2 * ρε.2) * n < (nearFullVerts E s ρε.2).card →
      NearlyPerfectCoverage E N' (nearFullVerts E s ρε.2) S)

/-- **Observation 7.8.** For $0 < \xi \ll \rho \le 1$: if $B$ is an upper
$(\rho, \xi)$-regular bipartite graph with parts $A$, $B'$ (on the vertex set $A \cup B'$)
such that $v(B) \le \rho |A|/\xi$ and every $v \in A$ has degree at least $2\rho|A|$, then $B$
has a matching covering $A$. -/
def Obs78Statement : Prop :=
  ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
  ∀ (W : Type) [Fintype W] [DecidableEq W] (A B : Finset W) (G : Finset (Finset W)),
    Disjoint A B → (∀ e ∈ G, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) →
    IsUpperRegGraphOn (A ∪ B) G ρ ξ → ((A ∪ B).card : ℝ) ≤ ρ * A.card / ξ →
    (∀ v ∈ A, 2 * ρ * A.card ≤ (degree G v : ℝ)) →
  ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ A ⊆ M.biUnion id

/-- **Observation 7.9.** For $0 < 1/m \ll \xi \ll \rho \le 1$: every upper
$(\rho, \xi)$-regular graph on an even number $m$ of vertices with minimum degree at least
$3\rho m/4$ has a perfect matching. -/
def Obs79Statement : Prop :=
  ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ m in atTop,
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : Finset W) (G : Finset (Finset W)),
    X.card = m → Even m → (∀ e ∈ G, e.card = 2 ∧ e ⊆ X) → IsUpperRegGraphOn X G ρ ξ →
    (∀ v ∈ X, 3 * ρ * m / 4 ≤ (degree G v : ℝ)) →
  ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ X ⊆ M.biUnion id

/-- **Lemma 7.11 (absorption for small matchings and huge edges).** For constants
$0 < 1/n_0 \ll \xi \ll \gamma \ll \rho, \varepsilon \ll 1$ and $n \ge n_0$: let $H$ be a
linear hypergraph on $n$ vertices, $R \subseteq E(G)$, $k \le \gamma n$, $S \subseteq U$ with
$|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$, and $N_1, \dots, N_k$
edge-disjoint matchings such that each $(H, N_i, R, S)$ is absorbable by smallness of $N_i$,
or absorbable by typicality of $R$ with $N_i$ not difficult. Then there are pairwise
edge-disjoint matchings $N_i' \supseteq N_i$ with $N_i' \setminus N_i \subseteq R$ having
perfect coverage of $U$ if $|U| \le (1 - 10\varepsilon) n$ and nearly-perfect coverage of $U$
with defects in $S$ otherwise. The paper's hierarchy also lists $\kappa$, which these two
kinds of absorbability do not involve; it is omitted. -/
def Lemma711Statement : Prop :=
  ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
  ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → ∀ R : Finset (Finset V), R ⊆ twoEdges id H →
  ∀ S : Finset V, S ⊆ nearFullVerts id H ρε.2 →
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      (γ + ρε.2) * n < (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ γ * n → ∀ N : Fin k → Finset (Finset V), IsMatchingSystem id H N →
    (∀ i, AbsorbableBySmallness id H (N i) R S ρε.1 ρε.2 γ ξ ∨
      (AbsorbableByTypicality id H (N i) R S ρε.1 ρε.2 γ ξ ∧ ¬ IsDifficult id H ρε.2 (N i))) →
  ∃ N' : Fin k → Finset (Finset V), IsMatchingSystem id H N' ∧
    (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
    (((nearFullVerts id H ρε.2).card : ℝ) ≤ (1 - 10 * ρε.2) * n →
      PerfectCoverage id N' (nearFullVerts id H ρε.2)) ∧
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      NearlyPerfectCoverage id N' (nearFullVerts id H ρε.2) S)

/-- **Lemma 7.12 (a difficult huge edge).** For $0 < 1/n_0 \ll \beta \ll 1$ and $n \ge n_0$:
let $H$ be a linear hypergraph on $n$ vertices with no singleton edge (edges here have at
least two vertices) and $e \in H$ huge ($|e| \ge \beta n/4$). Then (7.12:a) there is a
matching $M' \ni e$ with $M' \setminus \{e\} \subseteq E(G)$ covering every vertex of
$V^{(n-1)}(H)$ and all but at most five vertices of $V^{(n-2)}(H)$, or (7.12:b)
$\chi'(H) \le n$. The paper also assumes that $\{e\}$ is a difficult matching; its proof does
not use this, and the hypothesis is dropped (a strengthening). -/
def Lemma712Statement : Prop :=
  ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
  Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H → (∀ f ∈ H, 2 ≤ f.card) →
  ∀ e ∈ H, β * n / 4 ≤ (e.card : ℝ) →
    (∃ M ⊆ H, e ∈ M ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ f ∈ M, f ≠ e → f.card = 2) ∧ degEq H (n - 1) ⊆ M.biUnion id ∧
        (degEq H (n - 2) \ M.biUnion id).card ≤ 5) ∨
      EdgeColorable H n

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
