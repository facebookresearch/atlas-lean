/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sum
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Vocabulary for the proof of the Erdős–Faber–Lovász theorem

Definitions used by the statements of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023),
537–618 (arXiv:2101.04698). Throughout, `V` is a finite vertex type and $n$ is its number of
elements.

## Conventions

* A *linear multi-hypergraph* is an indexed family `E : ι → Finset V` restricted to a finite
  index set `s : Finset ι`; the simple hypergraph `H : Finset (Finset V)` is the case
  `E = id`, `s = H`. Matchings and colour classes are sets of indices.
* A graph is a `Finset (Finset V)` all of whose elements have two vertices.
* "$a = b \pm c$" is written $|a - b| \le c$ over `ℝ`.

## Main definitions

* `IsLinearFam`, `mdegree`, `IsMatchingFam`, `covered`, `IsMatchingSystem`: linear
  multi-hypergraphs, degrees, matchings $M$ with their vertex sets $V(M)$, and families of
  edge-disjoint matchings.
* `PerfectCoverage`, `NearlyPerfectCoverage`: Definition 2.1.
* `twoEdges`, `nbr`, `eBetween`, `highDeg`, `degEq`, `nbrs`, `vol`: the graph $H^{(2)}$,
  neighbourhoods $N_R(v)$, $e_G(S,T)$, $V^{(x)}_+$, $V^{(d)}$, $N_H(e)$, normalised volume.
* `IsFull`: Definition 2.2. `smallEdges`, `mediumEdges`, `largeEdges`, `extremalEdges`,
  `hugeEdges`: Definition 2.3.
* `predDeg`, `colorClass`, `IsBoundedColoring`, `IsUsefulPair`: orderings, colour classes,
  $\alpha$-bounded colourings and useful pairs (Sections 5 and 6).
* `IsTypical`, `IsUpperReg`, `IsUpperRegGraphOn`: Definition 7.1. `IsAbsorber`:
  Definition 7.2. `IsPseudorandom`: Definition 7.4. `AbsorbableByPseudorandomness`,
  `AbsorbableBySmallness`, `AbsorbableByTypicality`, `Absorbable`: Definition 7.5.
  `IsDifficult`: Definition 7.10.
* `IsLowerReg`, `IsLowerRegGraphOn`: Definition 9.3.
* `IsPseudorandomReservoir`, `IsRegularisingReservoir`, `IsReservoirA1`, `IsReservoirA2`,
  `IsReservoirB`: Definitions 10.1 and 10.2. `regEdge`, `regIndex`: Definition 10.5.
* `IsTypeAColoring`, `IsTypeBColoring`: the alternatives (6.1:a) and (6.1:b) of Theorem 6.1;
  `IsTypeA1`, `IsTypeA2`: Definition 11.1.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V] {ι : Type*}

/-! ### Linear multi-hypergraphs, matchings and coverage -/

/-- **Linear multi-hypergraph.** The family $(E_i)_{i \in s}$ is linear when
$|E_i \cap E_j| \le 1$ for all distinct indices $i, j \in s$. Edges of size one may repeat;
edges of size at least two cannot. -/
def IsLinearFam (E : ι → Finset V) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (E i ∩ E j).card ≤ 1

/-- **Degree in a multi-hypergraph.** $d(v)$ is the number of indices $i \in s$ with
$v \in E_i$. -/
def mdegree (E : ι → Finset V) (s : Finset ι) (v : V) : ℕ :=
  (s.filter fun i => v ∈ E i).card

/-- **Matching.** A set $M$ of indices is a matching when the edges $E_i$, $i \in M$, are
pairwise disjoint. -/
def IsMatchingFam (E : ι → Finset V) (M : Finset ι) : Prop :=
  (M : Set ι).PairwiseDisjoint E

/-- **Vertex set of a matching.** $V(M) = \bigcup_{i \in M} E_i$. -/
def covered (E : ι → Finset V) (M : Finset ι) : Finset V :=
  M.biUnion E

/-- **Edge-disjoint matchings.** $(N_c)_c$ is a family of pairwise edge-disjoint matchings of
the multi-hypergraph $(E, s)$: each $N_c \subseteq s$ is a matching and $N_c \cap N_d =
\emptyset$ for $c \ne d$. -/
def IsMatchingSystem {κ : Type*} (E : ι → Finset V) (s : Finset ι) (N : κ → Finset ι) :
    Prop :=
  (∀ c, N c ⊆ s ∧ IsMatchingFam E (N c)) ∧ Pairwise fun c d => Disjoint (N c) (N d)

/-- **Perfect coverage** (Definition 2.1). Every matching $N_c$ covers $U$. -/
def PerfectCoverage {κ : Type*} (E : ι → Finset V) (N : κ → Finset ι) (U : Finset V) :
    Prop :=
  ∀ c, U ⊆ covered E (N c)

/-- **Nearly-perfect coverage with defects in $S$** (Definition 2.1). (i) every $u \in U$ is
missed by at most one of the matchings $N_c$, and (ii) every $N_c$ misses at most one vertex
of $U$, and $U \setminus V(N_c) \subseteq S$. -/
def NearlyPerfectCoverage {κ : Type*} [Fintype κ] (E : ι → Finset V) (N : κ → Finset ι)
    (U S : Finset V) : Prop :=
  (∀ u ∈ U, (univ.filter fun c => u ∉ covered E (N c)).card ≤ 1) ∧
    ∀ c, (U \ covered E (N c)).card ≤ 1 ∧ U \ covered E (N c) ⊆ S

/-! ### Graph part, neighbourhoods, degrees and volume -/

/-- **Graph part** $G = H^{(2)}$. The set of edges $E_i$, $i \in s$, with exactly two
vertices. -/
def twoEdges (E : ι → Finset V) (s : Finset ι) : Finset (Finset V) :=
  (s.filter fun i => (E i).card = 2).image E

/-- **Neighbourhood in a graph.** $N_R(v) = \{u : \{u, v\} \in R\}$. -/
def nbr [Fintype V] (R : Finset (Finset V)) (v : V) : Finset V :=
  univ.filter fun u => {u, v} ∈ R

/-- **Edges between two sets.** $e_G(S, T)$ is the number of pairs $(s, t) \in S \times T$
with $\{s, t\} \in G$; for disjoint $S, T$ this is the number of edges of $G$ between them. -/
def eBetween (G : Finset (Finset V)) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p => {p.1, p.2} ∈ G).card

/-- **High-degree vertices.** $V^{(x)}_+(G) = \{v : d_G(v) \ge x n\}$, $n = |V|$. -/
noncomputable def highDeg [Fintype V] (G : Finset (Finset V)) (x : ℝ) : Finset V :=
  univ.filter fun v => x * (Fintype.card V : ℝ) ≤ (degree G v : ℝ)

/-- **Vertices of a given degree.** $V^{(d)}(H) = \{v : d_H(v) = d\}$. -/
def degEq [Fintype V] (H : Finset (Finset V)) (d : ℕ) : Finset V :=
  univ.filter fun v => degree H v = d

/-- **Neighbourhood of an edge.** $N_H(e)$ is the set of edges $f \in H$, $f \ne e$, with
$f \cap e \ne \emptyset$. -/
def nbrs (H : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  H.filter fun f => f ≠ e ∧ (f ∩ e).Nonempty

/-- **Normalised volume.** $\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} / \binom{n}{2}$,
$n = |V|$. -/
noncomputable def vol [Fintype V] (W : Finset (Finset V)) : ℝ :=
  (∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ)) / ((Fintype.card V).choose 2 : ℝ)

/-! ### Definitions 2.2 and 2.3 -/

/-- **$(\rho, \varepsilon)$-full** (Definition 2.2). With $G = H^{(2)}$ and $n = |V|$:
$|\{u : d_G(u) \ge (1 - \varepsilon) n\}| \ge (1 - 10\varepsilon) n$ and
$|\{v : d_G(v) = n - 1\}| \ge (\rho - 15 \varepsilon) n$. -/
def IsFull [Fintype V] (H : Finset (Finset V)) (ρ ε : ℝ) : Prop :=
  (1 - 10 * ε) * (Fintype.card V : ℝ) ≤ ((highDeg (twoEdges id H) (1 - ε)).card : ℝ) ∧
    (ρ - 15 * ε) * (Fintype.card V : ℝ) ≤
      ((degEq (twoEdges id H) (Fintype.card V - 1)).card : ℝ)

/-- **Small edges** (Definition 2.3). $H_{\mathrm{small}} = \{e \in H : |e| \le r_1\}$. -/
def smallEdges (H : Finset (Finset V)) (r₁ : ℕ) : Finset (Finset V) :=
  H.filter fun e => e.card ≤ r₁

/-- **Medium edges** (Definition 2.3). $H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$. -/
def mediumEdges (H : Finset (Finset V)) (r₁ r₀ : ℕ) : Finset (Finset V) :=
  H.filter fun e => r₁ < e.card ∧ e.card ≤ r₀

/-- **Large edges** (Definition 2.3). $H_{\mathrm{large}} = \{e \in H : |e| > r_0\}$. -/
def largeEdges (H : Finset (Finset V)) (r₀ : ℕ) : Finset (Finset V) :=
  H.filter fun e => r₀ < e.card

/-- **Medium or large edges.** $H_{\mathrm{med}} \cup H_{\mathrm{large}} =
\{e \in H : |e| > r_1\}$. -/
def largerEdges (H : Finset (Finset V)) (r₁ : ℕ) : Finset (Finset V) :=
  H.filter fun e => r₁ < e.card

/-- **FPP-extremal edges** (Definition 2.3). $H_{\mathrm{ex}} = \{e \in H : |e| = (1 \pm
\delta)\sqrt{n}\}$, i.e. $\bigl||e| - \sqrt n\bigr| \le \delta \sqrt n$. -/
noncomputable def extremalEdges [Fintype V] (H : Finset (Finset V)) (δ : ℝ) :
    Finset (Finset V) :=
  H.filter fun e => |(e.card : ℝ) - Real.sqrt (Fintype.card V)| ≤
    δ * Real.sqrt (Fintype.card V)

/-- **Huge edges** (Definition 2.3). $H_{\mathrm{huge}} = \{e \in H : |e| \ge \beta n / 4\}$. -/
noncomputable def hugeEdges [Fintype V] (H : Finset (Finset V)) (β : ℝ) : Finset (Finset V) :=
  H.filter fun e => β * (Fintype.card V : ℝ) / 4 ≤ (e.card : ℝ)

/-! ### Orderings, colourings and useful pairs (Sections 5 and 6) -/

/-- **Backward degree.** For a rank function `rk` (a linear order of the edges when injective
on $H$), $d^{\preceq}(e)$ is the number of $f \in N_H(e)$ with $\mathrm{rk}(f) <
\mathrm{rk}(e)$. -/
def predDeg (H : Finset (Finset V)) (rk : Finset V → ℕ) (e : Finset V) : ℕ :=
  (H.filter fun f => f ≠ e ∧ (f ∩ e).Nonempty ∧ rk f < rk e).card

/-- **Colour class.** $\varphi^{-1}(i) = \{e \in H : \varphi(e) = i\}$. -/
def colorClass {α : Type*} [DecidableEq α] (H : Finset (Finset V)) (c : Finset V → α)
    (i : α) : Finset (Finset V) :=
  H.filter fun e => c e = i

/-- **$\alpha$-bounded colouring** (Section 6.3). Every colour is assigned to at most one edge
of $H$, or its colour class covers at most $\alpha n$ vertices. -/
def IsBoundedColoring [Fintype V] {α : Type*} [DecidableEq α] (H : Finset (Finset V))
    (c : Finset V → α) (a : ℝ) : Prop :=
  ∀ i, (colorClass H c i).card ≤ 1 ∨
    ((covered id (colorClass H c i)).card : ℝ) ≤ a * Fintype.card V

/-- **Useful pair** (Section 5). Distinct intersecting edges $e, f \in H$ with
$|N_H(e) \cap N_H(f)| \le n - 2$. -/
def IsUsefulPair [Fintype V] (H : Finset (Finset V)) (e f : Finset V) : Prop :=
  e ∈ H ∧ f ∈ H ∧ e ≠ f ∧ (e ∩ f).Nonempty ∧
    (nbrs H e ∩ nbrs H f).card + 2 ≤ Fintype.card V

/-! ### Regularity, typicality and absorbers (Sections 7 and 9) -/

/-- **Typicality** (Definition 7.1). $R$ is $(\rho, \gamma, G)$-typical with respect to
$\mathcal V$ if for all $X \in \mathcal V$ and all $v$:
$|N_R(v) \cap X| = \rho |N_G(v) \cap X| \pm \gamma n$ and
$|N_R(v) \setminus X| = \rho |N_G(v) \setminus X| \pm \gamma n$. -/
def IsTypical [Fintype V] (R G 𝒱 : Finset (Finset V)) (ρ γ : ℝ) : Prop :=
  ∀ X ∈ 𝒱, ∀ v, |((nbr R v ∩ X).card : ℝ) - ρ * (nbr G v ∩ X).card| ≤
      γ * Fintype.card V ∧
    |((nbr R v \ X).card : ℝ) - ρ * (nbr G v \ X).card| ≤ γ * Fintype.card V

/-- **Upper regularity** (Definition 7.1). $R$ is upper $(\rho, \xi, G)$-regular if for all
disjoint $S, T$ with $|S|, |T| \ge \xi n$: $|E_G(S, T) \cap R| \le \rho e_G(S, T) +
\xi |S||T|$. -/
def IsUpperReg [Fintype V] (R G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S T : Finset V, Disjoint S T → ξ * Fintype.card V ≤ S.card → ξ * Fintype.card V ≤ T.card →
    (eBetween (G ∩ R) S T : ℝ) ≤ ρ * eBetween G S T + ξ * S.card * T.card

/-- **Upper regular graph on a vertex set** (Definition 7.1). The graph $G$ on the vertex set
$X$ is upper $(\rho, \xi)$-regular if $e_G(S, T) \le (\rho + \xi)|S||T|$ for all disjoint
$S, T \subseteq X$ with $|S|, |T| \ge \xi |X|$. -/
def IsUpperRegGraphOn (X : Finset V) (G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S ⊆ X, ∀ T ⊆ X, Disjoint S T → ξ * X.card ≤ S.card → ξ * X.card ≤ T.card →
    (eBetween G S T : ℝ) ≤ (ρ + ξ) * S.card * T.card

/-- **Lower regularity** (Definition 9.3). $R$ is lower $(\rho, \xi, G)$-regular if for all
disjoint $S, T$ with $|S|, |T| \ge \xi n$: $|E_G(S, T) \cap R| \ge \rho e_G(S, T) -
\xi |S||T|$. -/
def IsLowerReg [Fintype V] (R G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S T : Finset V, Disjoint S T → ξ * Fintype.card V ≤ S.card → ξ * Fintype.card V ≤ T.card →
    ρ * eBetween G S T - ξ * S.card * T.card ≤ (eBetween (G ∩ R) S T : ℝ)

/-- **Lower regular graph on a vertex set** (Definition 9.3). The graph $G$ on the vertex set
$X$ is lower $(\rho, \xi)$-regular if $e_G(S, T) \ge (\rho - \xi)|S||T|$ for all disjoint
$S, T \subseteq X$ with $|S|, |T| \ge \xi |X|$. -/
def IsLowerRegGraphOn (X : Finset V) (G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S ⊆ X, ∀ T ⊆ X, Disjoint S T → ξ * X.card ≤ S.card → ξ * X.card ≤ T.card →
    (ρ - ξ) * S.card * T.card ≤ (eBetween G S T : ℝ)

/-- **The set $U$.** $U = V^{(1-\varepsilon)}_+(G)$ for $G = H^{(2)}$: the vertices with at
least $(1 - \varepsilon) n$ neighbours in the graph part. -/
noncomputable def nearFullVerts [Fintype V] (E : ι → Finset V) (s : Finset ι) (ε : ℝ) :
    Finset V :=
  highDeg (twoEdges E s) (1 - ε)

/-- **The graph $G'$.** The edges of $G = H^{(2)}$ with at least one vertex in
$U = V^{(1-\varepsilon)}_+(G)$. -/
noncomputable def nearFullGraph [Fintype V] (E : ι → Finset V) (s : Finset ι) (ε : ℝ) :
    Finset (Finset V) :=
  (twoEdges E s).filter fun e => (e ∩ nearFullVerts E s ε).Nonempty

/-- **Absorber** (Definition 7.2). $R$ is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for
$\mathcal V$ if (i) $R \subseteq E(G')$, (ii) $R$ is $(\rho, \gamma, G')$-typical with respect
to $\mathcal V$, and (iii) $R$ is upper $(\rho, \xi, G')$-regular. -/
def IsAbsorber [Fintype V] (E : ι → Finset V) (s : Finset ι) (𝒱 R : Finset (Finset V))
    (ρ γ ξ ε : ℝ) : Prop :=
  R ⊆ nearFullGraph E s ε ∧ IsTypical R (nearFullGraph E s ε) 𝒱 ρ γ ∧
    IsUpperReg R (nearFullGraph E s ε) ρ ξ

/-- **Pseudorandom matching** (Definition 7.4, without the matching condition).
$|S \setminus V(M)| = \gamma |S| \pm \kappa n$ for every $S \in \mathcal F$. -/
def IsPseudorandom [Fintype V] (E : ι → Finset V) (M : Finset ι) (F : Finset (Finset V))
    (γ κ : ℝ) : Prop :=
  ∀ S ∈ F, |((S \ covered E M).card : ℝ) - γ * S.card| ≤ κ * Fintype.card V

/-- **The family $\mathcal F(R)$** (Definition 7.5).
$\{N_R(u) \cap U : u \in U\} \cup \{N_R(u) \setminus U : u \in U\}$. -/
def absorptionFamily [Fintype V] (R : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  U.image (fun u => nbr R u ∩ U) ∪ U.image (fun u => nbr R u \ U)

/-- **Common part of absorbability** (Definition 7.5, (AB1) and (AB2) with the setting).
$S \subseteq U$, $R \subseteq E(G)$, $M \subseteq s$ is a matching, $U, V \in \mathcal V$,
$R$ is a $(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$, and $M \subseteq
H \setminus R$. -/
def AbsorbableBase [Fintype V] (E : ι → Finset V) (s M : Finset ι) (R : Finset (Finset V))
    (S : Finset V) (𝒱 : Finset (Finset V)) (ρ ε γ ξ : ℝ) : Prop :=
  S ⊆ nearFullVerts E s ε ∧ R ⊆ twoEdges E s ∧ M ⊆ s ∧ IsMatchingFam E M ∧
    nearFullVerts E s ε ∈ 𝒱 ∧ univ ∈ 𝒱 ∧ IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε ∧
    ∀ i ∈ M, E i ∉ R

/-- **Absorbable by pseudorandomness** (Definition 7.5, (AB3)(i)). For some $\mathcal V$, the
common part holds and $M$ is $(\gamma, \kappa)$-pseudorandom with respect to
$\mathcal F(R) \cup \{U, S\}$. -/
def AbsorbableByPseudorandomness [Fintype V] (E : ι → Finset V) (s M : Finset ι)
    (R : Finset (Finset V)) (S : Finset V) (ρ ε γ κ ξ : ℝ) : Prop :=
  ∃ 𝒱, AbsorbableBase E s M R S 𝒱 ρ ε γ ξ ∧
    IsPseudorandom E M
      (insert (nearFullVerts E s ε) (insert S (absorptionFamily R (nearFullVerts E s ε)))) γ κ

/-- **Absorbable by smallness** (Definition 7.5, (AB3)(ii)). For some $\mathcal V$, the common
part holds and $|V(M)| \le \gamma n$. -/
def AbsorbableBySmallness [Fintype V] (E : ι → Finset V) (s M : Finset ι)
    (R : Finset (Finset V)) (S : Finset V) (ρ ε γ ξ : ℝ) : Prop :=
  ∃ 𝒱, AbsorbableBase E s M R S 𝒱 ρ ε γ ξ ∧
    ((covered E M).card : ℝ) ≤ γ * Fintype.card V

/-- **Absorbable by typicality** (Definition 7.5, (AB3)(iii)). For some $\mathcal V$, the
common part holds, $|V(M) \cap U| \le \varepsilon n$, and $U \cup V(M), U \setminus V(M) \in
\mathcal V$. -/
def AbsorbableByTypicality [Fintype V] (E : ι → Finset V) (s M : Finset ι)
    (R : Finset (Finset V)) (S : Finset V) (ρ ε γ ξ : ℝ) : Prop :=
  ∃ 𝒱, AbsorbableBase E s M R S 𝒱 ρ ε γ ξ ∧
    ((covered E M ∩ nearFullVerts E s ε).card : ℝ) ≤ ε * Fintype.card V ∧
    nearFullVerts E s ε ∪ covered E M ∈ 𝒱 ∧ nearFullVerts E s ε \ covered E M ∈ 𝒱

/-- **Absorbable** (Definition 7.5). $(H, M, R, S)$ is
$(\rho, \varepsilon, \gamma, \kappa, \xi)$-absorbable by pseudorandomness, by smallness or by
typicality. -/
def Absorbable [Fintype V] (E : ι → Finset V) (s M : Finset ι) (R : Finset (Finset V))
    (S : Finset V) (ρ ε γ κ ξ : ℝ) : Prop :=
  AbsorbableByPseudorandomness E s M R S ρ ε γ κ ξ ∨ AbsorbableBySmallness E s M R S ρ ε γ ξ ∨
    AbsorbableByTypicality E s M R S ρ ε γ ξ

/-- **Difficult matching** (Definition 7.10). $|V \setminus U| \ge 2$ and $M$ covers at least
$3|V \setminus U|/4$ of the vertices of $V \setminus U$. -/
def IsDifficult [Fintype V] (E : ι → Finset V) (s : Finset ι) (ε : ℝ) (M : Finset ι) : Prop :=
  2 ≤ (univ \ nearFullVerts E s ε).card ∧
    3 * (univ \ nearFullVerts E s ε).card ≤
      4 * ((univ \ nearFullVerts E s ε) ∩ covered E M).card

/-! ### Reservoirs and the regularised multi-hypergraph (Section 10) -/

/-- **Pseudorandom reservoir** (Definition 10.1). $R_{\mathrm{res}} \subseteq E(G)$ with
(P1) $d_{R_{\mathrm{res}}}(v) = \rho d_G(v) \pm \xi n$ for all $v$, and (P2)
$R_{\mathrm{res}} \cap E(G')$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for
$\mathcal V$. -/
def IsPseudorandomReservoir [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  Rres ⊆ twoEdges id H ∧
    (∀ v, |(degree Rres v : ℝ) - ρ * degree (twoEdges id H) v| ≤ ξ * Fintype.card V) ∧
    IsAbsorber id H 𝒱 (Rres ∩ nearFullGraph id H ε) ρ ξ ξ ε

/-- **Regularising reservoir** (Definition 10.1). $R_{\mathrm{abs}}$ is a
$(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$, $R_{\mathrm{reg}} \subseteq
E(G) \setminus R_{\mathrm{abs}}$, and $R_{\mathrm{res}} = R_{\mathrm{abs}} \cup
R_{\mathrm{reg}}$ satisfies (R1) $d_{R_{\mathrm{res}}}(v) = \rho d_G(v) \pm \xi n$ for
$v \in U$ and (R2) $\max(\rho d_G(w), (\rho - 20\varepsilon) n) \le d_{R_{\mathrm{res}}}(w)
\le \rho (1 - \varepsilon) n + \xi n$ for $w \notin U$. -/
def IsRegularisingReservoir [Fintype V] (H 𝒱 Rabs Rreg : Finset (Finset V)) (ρ ξ ε : ℝ) :
    Prop :=
  IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε ∧ Rreg ⊆ twoEdges id H \ Rabs ∧
    (∀ v ∈ nearFullVerts id H ε, |(degree (Rabs ∪ Rreg) v : ℝ) -
      ρ * degree (twoEdges id H) v| ≤ ξ * Fintype.card V) ∧
    ∀ w ∉ nearFullVerts id H ε,
      max (ρ * degree (twoEdges id H) w) ((ρ - 20 * ε) * Fintype.card V) ≤
          (degree (Rabs ∪ Rreg) w : ℝ) ∧
        (degree (Rabs ∪ Rreg) w : ℝ) ≤ ρ * (1 - ε) * Fintype.card V + ξ * Fintype.card V

/-- **Reservoir of Type $A_1$** (Definition 10.2). A $(\rho, \xi, \varepsilon,
\mathcal V)$-pseudorandom reservoir. -/
def IsReservoirA1 [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  IsPseudorandomReservoir H 𝒱 Rres ρ ξ ε

/-- **Reservoir of Type $A_2$** (Definition 10.2). $R_{\mathrm{res}} = R_{\mathrm{abs}} \cup
R_{\mathrm{reg}}$ where $R_{\mathrm{abs}}$ is a $(\rho/2, \xi, \xi, \varepsilon)$-absorber for
$\mathcal V$ that is lower $(\rho/2, \xi, G')$-regular and $R_{\mathrm{reg}}$ is a
$(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir. -/
def IsReservoirA2 [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  ∃ Rabs Rreg, Rres = Rabs ∪ Rreg ∧ IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε ∧
    IsLowerReg Rabs (nearFullGraph id H ε) (ρ / 2) ξ ∧
    IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε

/-- **Reservoir of Type $B$** (Definition 10.2). A $(\rho, \xi, \xi, \varepsilon)$-absorber for
$\mathcal V$ (in particular $R_{\mathrm{res}} \subseteq E(G)$). -/
def IsReservoirB [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  IsAbsorber id H 𝒱 Rres ρ ξ ξ ε

/-- **Edges of the regularised multi-hypergraph** (Definition 10.5). The index `inl e` stands
for the edge $e$ of $H$, the index `inr (w, k)` for the $k$-th added singleton $\{w\}$. -/
def regEdge : Finset V ⊕ (V × ℕ) → Finset V :=
  Sum.elim id fun p => {p.1}

/-- **Index set of $H_{\mathrm{reg}}$** (Definition 10.5). $H$ together with
$\max(0, n - 3 - d_H(w))$ singleton edges $\{w\}$ at each vertex $w$. -/
def regIndex [Fintype V] (H : Finset (Finset V)) : Finset (Finset V ⊕ (V × ℕ)) :=
  H.disjSum ((univ ×ˢ range (Fintype.card V)).filter fun p =>
    p.2 < Fintype.card V - 3 - degree H p.1)

/-! ### Colourings of medium and large edges (Theorem 6.1, Definition 11.1) -/

/-- **Type A colouring** ((6.1:a) of Theorem 6.1). A proper colouring $c$ of $H$ into
$[n]$ using at most $(1 - \sigma) n$ colours such that (i) a colour assigned to a huge edge is
assigned to no other edge, (ii) every medium edge gets a colour from a set $C_{\mathrm{med}}$
with $|C_{\mathrm{med}}| \le \gamma_1 n$ whose colour classes each cover at most
$\gamma_1 n$ vertices, and (iii) every colour outside $C_{\mathrm{med}}$ not assigned to a
huge edge has a colour class covering at most $\beta n$ vertices. -/
def IsTypeAColoring [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ σ : ℝ)
    (c : Finset V → Fin (Fintype.card V)) : Prop :=
  IsProperEdgeColoring H c ∧ ((H.image c).card : ℝ) ≤ (1 - σ) * Fintype.card V ∧
    (∀ e ∈ hugeEdges H β, ∀ f ∈ H, f ≠ e → c f ≠ c e) ∧
    ∃ Cmed : Finset (Fin (Fintype.card V)), (Cmed.card : ℝ) ≤ γ₁ * Fintype.card V ∧
      (∀ e ∈ mediumEdges H r₁ r₀, c e ∈ Cmed) ∧
      (∀ i ∈ Cmed, ((covered id (colorClass H c i)).card : ℝ) ≤ γ₁ * Fintype.card V) ∧
      ∀ i ∉ Cmed, (∀ e ∈ hugeEdges H β, c e ≠ i) →
        ((covered id (colorClass H c i)).card : ℝ) ≤ β * Fintype.card V

/-- **Type B colouring** ((6.1:b) of Theorem 6.1). The FPP-extremal edges have volume at least
$1 - \delta$, and $c$ is a proper colouring of $H$ into $[n]$ such that (i) the colour class
of every colour assigned to a huge edge covers at most $\delta n$ vertices, (ii) every medium
edge gets a colour from a set $C_{\mathrm{med}}$ with $|C_{\mathrm{med}}| \le \gamma_2 n$
whose colour classes each cover at most $\gamma_1 n$ vertices, and (iii) every colour outside
$C_{\mathrm{med}}$ not assigned to a huge edge has a colour class covering at most
$\beta n$ vertices. -/
def IsTypeBColoring [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ δ γ₂ : ℝ)
    (c : Finset V → Fin (Fintype.card V)) : Prop :=
  1 - δ ≤ vol (extremalEdges H δ) ∧ IsProperEdgeColoring H c ∧
    (∀ e ∈ hugeEdges H β,
      ((covered id (colorClass H c (c e))).card : ℝ) ≤ δ * Fintype.card V) ∧
    ∃ Cmed : Finset (Fin (Fintype.card V)), (Cmed.card : ℝ) ≤ γ₂ * Fintype.card V ∧
      (∀ e ∈ mediumEdges H r₁ r₀, c e ∈ Cmed) ∧
      (∀ i ∈ Cmed, ((covered id (colorClass H c i)).card : ℝ) ≤ γ₁ * Fintype.card V) ∧
      ∀ i ∉ Cmed, (∀ e ∈ hugeEdges H β, c e ≠ i) →
        ((covered id (colorClass H c i)).card : ℝ) ≤ β * Fintype.card V

/-- **$(H, \varphi)$ of Type $A_1$** (Definition 11.1). $\varphi$ is a Type A colouring of
$H_{\mathrm{med}} \cup H_{\mathrm{large}}$ and $H$ is not $(\rho, \varepsilon)$-full. -/
def IsTypeA1 [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ σ ρ ε : ℝ)
    (φ : Finset V → Fin (Fintype.card V)) : Prop :=
  IsTypeAColoring (largerEdges H r₁) r₁ r₀ β γ₁ σ φ ∧ ¬ IsFull H ρ ε

/-- **$(H, \varphi)$ of Type $A_2$** (Definition 11.1). $\varphi$ is a Type A colouring of
$H_{\mathrm{med}} \cup H_{\mathrm{large}}$ and $H$ is $(\rho, \varepsilon)$-full. -/
def IsTypeA2 [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ σ ρ ε : ℝ)
    (φ : Finset V → Fin (Fintype.card V)) : Prop :=
  IsTypeAColoring (largerEdges H r₁) r₁ r₀ β γ₁ σ φ ∧ IsFull H ρ ε

/-! ### Basic API -/

/-- A simple hypergraph is linear as a multi-hypergraph exactly when it is linear. -/
@[simp] theorem isLinearFam_id {H : Finset (Finset V)} : IsLinearFam id H ↔ IsLinear H :=
  Iff.rfl

/-- A sub-multi-hypergraph of a linear multi-hypergraph is linear. -/
theorem IsLinearFam.mono {E : ι → Finset V} {s s' : Finset ι} (h : IsLinearFam E s)
    (hs : s' ⊆ s) : IsLinearFam E s' :=
  fun i hi j hj hij => h i (hs hi) j (hs hj) hij

/-- In a linear multi-hypergraph, an edge with at least two vertices has a single index. -/
theorem IsLinearFam.eq_of_eq {E : ι → Finset V} {s : Finset ι} (h : IsLinearFam E s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (heq : E i = E j) (h2 : 2 ≤ (E i).card) : i = j := by
  by_contra hne
  have h1 := h i hi j hj hne
  rw [heq, Finset.inter_self] at h1
  rw [heq] at h2
  omega

/-- The multi-hypergraph degree of a simple hypergraph is its degree. -/
@[simp] theorem mdegree_id {H : Finset (Finset V)} {v : V} : mdegree id H v = degree H v :=
  rfl

/-- $e \in H^{(2)}$ iff $e = E_i$ for some $i \in s$ with $|E_i| = 2$. -/
theorem mem_twoEdges {E : ι → Finset V} {s : Finset ι} {e : Finset V} :
    e ∈ twoEdges E s ↔ ∃ i ∈ s, (E i).card = 2 ∧ E i = e := by
  simp [twoEdges, and_assoc]

/-- Every edge of $H^{(2)}$ has two vertices. -/
theorem card_eq_two_of_mem_twoEdges {E : ι → Finset V} {s : Finset ι} {e : Finset V}
    (h : e ∈ twoEdges E s) : e.card = 2 := by
  obtain ⟨i, -, hi, rfl⟩ := mem_twoEdges.1 h
  exact hi

/-- For a simple hypergraph, $H^{(2)} = \{e \in H : |e| = 2\}$. -/
theorem twoEdges_id {H : Finset (Finset V)} : twoEdges id H = H.filter fun e => e.card = 2 := by
  simp [twoEdges]

/-- $H^{(2)}$ is monotone in the index set. -/
theorem twoEdges_mono {E : ι → Finset V} {s s' : Finset ι} (hs : s' ⊆ s) :
    twoEdges E s' ⊆ twoEdges E s :=
  Finset.image_subset_image (Finset.filter_subset_filter _ hs)

/-- $v \in V(M)$ iff $v \in E_i$ for some $i \in M$. -/
@[simp] theorem mem_covered {E : ι → Finset V} {M : Finset ι} {v : V} :
    v ∈ covered E M ↔ ∃ i ∈ M, v ∈ E i := by
  simp [covered]

/-- $u \in N_R(v)$ iff $\{u, v\} \in R$. -/
@[simp] theorem mem_nbr [Fintype V] {R : Finset (Finset V)} {u v : V} :
    u ∈ nbr R v ↔ {u, v} ∈ R := by
  simp [nbr]

/-- $v \in V^{(x)}_+(G)$ iff $d_G(v) \ge x n$. -/
@[simp] theorem mem_highDeg [Fintype V] {G : Finset (Finset V)} {x : ℝ} {v : V} :
    v ∈ highDeg G x ↔ x * (Fintype.card V : ℝ) ≤ (degree G v : ℝ) := by
  simp [highDeg]

/-- $v \in V^{(d)}(H)$ iff $d_H(v) = d$. -/
@[simp] theorem mem_degEq [Fintype V] {H : Finset (Finset V)} {d : ℕ} {v : V} :
    v ∈ degEq H d ↔ degree H v = d := by
  simp [degEq]

/-- $f \in N_H(e)$ iff $f \in H$, $f \ne e$ and $f \cap e \ne \emptyset$. -/
@[simp] theorem mem_nbrs {H : Finset (Finset V)} {e f : Finset V} :
    f ∈ nbrs H e ↔ f ∈ H ∧ f ≠ e ∧ (f ∩ e).Nonempty := by
  simp [nbrs]

omit [DecidableEq V] in
/-- $e \in \varphi^{-1}(i)$ iff $e \in H$ and $\varphi(e) = i$. -/
@[simp] theorem mem_colorClass {α : Type*} [DecidableEq α] {H : Finset (Finset V)}
    {c : Finset V → α} {i : α} {e : Finset V} : e ∈ colorClass H c i ↔ e ∈ H ∧ c e = i := by
  simp [colorClass]

omit [DecidableEq V] in
/-- $H_{\mathrm{small}} \subseteq H$. -/
theorem smallEdges_subset {H : Finset (Finset V)} {r₁ : ℕ} : smallEdges H r₁ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
/-- $H_{\mathrm{med}} \subseteq H$. -/
theorem mediumEdges_subset {H : Finset (Finset V)} {r₁ r₀ : ℕ} : mediumEdges H r₁ r₀ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
/-- $H_{\mathrm{large}} \subseteq H$. -/
theorem largeEdges_subset {H : Finset (Finset V)} {r₀ : ℕ} : largeEdges H r₀ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
/-- $H_{\mathrm{med}} \cup H_{\mathrm{large}} \subseteq H$. -/
theorem largerEdges_subset {H : Finset (Finset V)} {r₁ : ℕ} : largerEdges H r₁ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
/-- $H_{\mathrm{ex}} \subseteq H$. -/
theorem extremalEdges_subset [Fintype V] {H : Finset (Finset V)} {δ : ℝ} :
    extremalEdges H δ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
/-- $H_{\mathrm{huge}} \subseteq H$. -/
theorem hugeEdges_subset [Fintype V] {H : Finset (Finset V)} {β : ℝ} : hugeEdges H β ⊆ H :=
  Finset.filter_subset _ _

/-- The small, medium and large edges together are all edges (Definition 2.3). -/
theorem smallEdges_union_mediumEdges_union_largeEdges {H : Finset (Finset V)} {r₁ r₀ : ℕ} :
    smallEdges H r₁ ∪ mediumEdges H r₁ r₀ ∪ largeEdges H r₀ = H := by
  ext e
  simp only [smallEdges, mediumEdges, largeEdges, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  · intro h
    by_cases h1 : e.card ≤ r₁
    · exact Or.inl (Or.inl ⟨h, h1⟩)
    by_cases h2 : e.card ≤ r₀
    · exact Or.inl (Or.inr ⟨h, by omega, h2⟩)
    · exact Or.inr ⟨h, by omega⟩

/-- A set of edges of a linear hypergraph has normalised volume at most one. -/
theorem IsLinear.vol_le_one [Fintype V] {H W : Finset (Finset V)} (hH : IsLinear H)
    (hW : W ⊆ H) : vol W ≤ 1 := by
  unfold vol
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (Finset.sum_le_sum_of_subset hW).trans hH.sum_choose_two_le

/-- Perfect coverage implies nearly-perfect coverage with defects in any set. -/
theorem PerfectCoverage.nearlyPerfectCoverage {κ : Type*} [Fintype κ] {E : ι → Finset V}
    {N : κ → Finset ι} {U : Finset V} (h : PerfectCoverage E N U) (S : Finset V) :
    NearlyPerfectCoverage E N U S := by
  refine ⟨fun u hu => ?_, fun c => ?_⟩
  · rw [Finset.card_le_one]
    intro a ha
    exact absurd (h a hu) (Finset.mem_filter.1 ha).2
  · rw [Finset.sdiff_eq_empty_iff_subset.2 (h c)]
    exact ⟨by simp, Finset.empty_subset _⟩

/-- Typicality with error $\gamma n$ implies typicality with any larger error. -/
theorem IsTypical.mono [Fintype V] {R G 𝒱 : Finset (Finset V)} {ρ γ γ' : ℝ}
    (h : IsTypical R G 𝒱 ρ γ) (hγ : γ ≤ γ') : IsTypical R G 𝒱 ρ γ' := by
  intro X hX v
  obtain ⟨h1, h2⟩ := h X hX v
  have : γ * (Fintype.card V : ℝ) ≤ γ' * Fintype.card V :=
    mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
  exact ⟨h1.trans this, h2.trans this⟩

/-- An absorber with typicality error $\gamma$ is one for every $\gamma' \ge \gamma$. -/
theorem IsAbsorber.mono_gamma [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ γ' ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε)
    (hγ : γ ≤ γ') : IsAbsorber E s 𝒱 R ρ γ' ξ ε :=
  ⟨h.1, h.2.1.mono hγ, h.2.2⟩

omit [DecidableEq V] in
/-- The index `inl e` of $H_{\mathrm{reg}}$ is the edge $e$. -/
@[simp] theorem regEdge_inl (e : Finset V) : regEdge (Sum.inl e : Finset V ⊕ (V × ℕ)) = e :=
  rfl

omit [DecidableEq V] in
/-- The index `inr (w, k)` of $H_{\mathrm{reg}}$ is the singleton $\{w\}$. -/
@[simp] theorem regEdge_inr (p : V × ℕ) : regEdge (Sum.inr p : Finset V ⊕ (V × ℕ)) = {p.1} :=
  rfl

/-- The regularised multi-hypergraph of a linear hypergraph is linear. -/
theorem IsLinear.isLinearFam_regIndex [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) :
    IsLinearFam regEdge (regIndex H) := by
  intro i hi j hj hij
  rcases i with e | p <;> rcases j with f | q
  · exact hH e (Finset.inl_mem_disjSum.1 hi) f (Finset.inl_mem_disjSum.1 hj)
      (fun h => hij (h ▸ rfl))
  · exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)

end MathlibExt.Combinatorics.LinearHypergraph
