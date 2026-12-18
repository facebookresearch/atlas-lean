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

/-- **Linear multi-hypergraph.** Let $V$ be a type and $H = (E_i)_{i \in s}$ a multi-hypergraph on
$V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. It is *linear*
if $|E_i \cap E_j| \le 1$ for all distinct indices $i, j \in s$. Empty and one-vertex edges may
repeat; an edge with at least two vertices occurs at only one index.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def IsLinearFam (E : ι → Finset V) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (E i ∩ E j).card ≤ 1

/-- **Degree in a multi-hypergraph.** Let $(E_i)_{i \in s}$ be a multi-hypergraph on a type $V$ and
$v \in V$. Its degree $d(v)$ is the number of indices $i \in s$ with $v \in E_i$; an edge that
occurs at several indices is counted once for each.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def mdegree (E : ι → Finset V) (s : Finset ι) (v : V) : ℕ :=
  (s.filter fun i => v ∈ E i).card

/-- **Matching.** Let $(E_i)_i$ be a family of finite subsets of a type $V$. A finite set $M$ of
indices is a *matching* if $E_i \cap E_j = \emptyset$ for all distinct $i, j \in M$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def IsMatchingFam (E : ι → Finset V) (M : Finset ι) : Prop :=
  (M : Set ι).PairwiseDisjoint E

/-- **Vertex set of a matching.** Let $(E_i)_i$ be a family of finite subsets of a type $V$ and $M$
a finite set of indices. Then $V(M) = \bigcup_{i \in M} E_i$, the set of vertices covered by $M$. It
is defined whether or not $M$ is a matching.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def covered (E : ι → Finset V) (M : Finset ι) : Finset V :=
  M.biUnion E

/- **Edge-disjoint matchings.** Let $V$ be a type and $H = (E_i)_{i \in s}$ a multi-hypergraph on
$V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. A family
$(N_c)_{c \in C}$ of finite sets of indices, indexed by a type $C$, is a family of *edge-disjoint
matchings* of $(E_i)_{i \in s}$ if every $N_c \subseteq s$ is a matching ($E_i \cap E_j = \emptyset$
for distinct $i, j \in N_c$) and $N_c \cap N_d = \emptyset$ for all distinct $c, d \in C$. -/
def IsMatchingSystem {κ : Type*} (E : ι → Finset V) (s : Finset ι) (N : κ → Finset ι) :
    Prop :=
  (∀ c, N c ⊆ s ∧ IsMatchingFam E (N c)) ∧ Pairwise fun c d => Disjoint (N c) (N d)

/-- **Perfect coverage** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.1). Let $(E_i)_i$ be a family
of finite subsets of a type $V$, let $(N_c)_{c \in C}$ be a family of finite sets of indices,
indexed by a type $C$, and let $U \subseteq V$ be finite. The family $(N_c)_{c \in C}$ has *perfect
coverage* of $U$ if $U \subseteq V(N_c) = \bigcup_{i \in N_c} E_i$ for every $c \in C$. The paper
also assumes that the $N_c$ are edge-disjoint matchings of a linear multi-hypergraph; this
definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.1)][kang2023efl]. -/
def PerfectCoverage {κ : Type*} (E : ι → Finset V) (N : κ → Finset ι) (U : Finset V) :
    Prop :=
  ∀ c, U ⊆ covered E (N c)

/-- **Nearly-perfect coverage** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.1). Let $(E_i)_i$ be a
family of finite subsets of a type $V$, let $(N_c)_{c \in C}$ be a family of finite sets of indices,
indexed by a finite type $C$, and let $U, S \subseteq V$ be finite. Write
$V(N_c) = \bigcup_{i \in N_c} E_i$. The family $(N_c)_{c \in C}$ has *nearly-perfect coverage* of
$U$ with defects in $S$ if (i) every $u \in U$ lies outside $V(N_c)$ for at most one $c \in C$, and
(ii) for every $c \in C$, at most one vertex of $U$ lies outside $V(N_c)$ and
$U \setminus V(N_c) \subseteq S$. The paper also assumes that the $N_c$ are edge-disjoint matchings
of a linear multi-hypergraph and that $S \subseteq U$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.1)][kang2023efl]. -/
def NearlyPerfectCoverage {κ : Type*} [Fintype κ] (E : ι → Finset V) (N : κ → Finset ι)
    (U S : Finset V) : Prop :=
  (∀ u ∈ U, (univ.filter fun c => u ∉ covered E (N c)).card ≤ 1) ∧
    ∀ c, (U \ covered E (N c)).card ≤ 1 ∧ U \ covered E (N c) ⊆ S

/-! ### Graph part, neighbourhoods, degrees and volume -/

/-- **Graph part $H^{(2)}$.** Let $(E_i)_{i \in s}$ be a multi-hypergraph on a type $V$. Its graph
part is the set $H^{(2)} = \{E_i : i \in s,\ |E_i| = 2\}$ of its edges with exactly two vertices, a
graph on $V$; an edge that occurs at several indices appears once.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def twoEdges (E : ι → Finset V) (s : Finset ι) : Finset (Finset V) :=
  (s.filter fun i => (E i).card = 2).image E

/- **Neighbourhood in a graph.** Let $V$ be a finite type, $R$ a set of finite subsets of $V$ and
$v \in V$. Then $N_R(v) = \{u \in V : \{u, v\} \in R\}$. When $R$ is a graph this is the
neighbourhood of $v$; in general $v \in N_R(v)$ exactly when $\{v\} \in R$. -/
def nbr [Fintype V] (R : Finset (Finset V)) (v : V) : Finset V :=
  univ.filter fun u => {u, v} ∈ R

/- **Edges between two vertex sets.** Let $G$ be a finite set of finite subsets of a type $V$ and
let $S, T \subseteq V$ be finite. Then $e_G(S, T)$ is the number of pairs $(s, t) \in S \times T$
with $\{s, t\} \in G$. For disjoint $S$ and $T$ and a graph $G$ this is the number of edges of $G$
with one vertex in $S$ and the other in $T$. -/
def eBetween (G : Finset (Finset V)) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p => {p.1, p.2} ∈ G).card

/-- **High-degree vertices.** Let $V$ be a finite type with $n = |V|$ elements, let $G$ be a finite
set of finite subsets of $V$ and let $x$ be a real number. Then
$V^{(x)}_+(G) = \{v \in V : d_G(v) \ge x n\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
noncomputable def highDeg [Fintype V] (G : Finset (Finset V)) (x : ℝ) : Finset V :=
  univ.filter fun v => x * (Fintype.card V : ℝ) ≤ (degree G v : ℝ)

/-- **Vertices of a given degree.** Let $V$ be a finite type, $H$ a finite hypergraph on $V$ and
$d \in \mathbb{N}$. Then $V^{(d)}(H) = \{v \in V : d_H(v) = d\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def degEq [Fintype V] (H : Finset (Finset V)) (d : ℕ) : Finset V :=
  univ.filter fun v => degree H v = d

/-- **Neighbourhood of an edge.** Let $H$ be a finite hypergraph on a type $V$ and $e \subseteq V$
finite. Then $N_H(e) = \{f \in H : f \ne e,\ f \cap e \ne \emptyset\}$, the set of edges of $H$
other than $e$ that meet $e$; here $e$ need not be an edge of $H$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def nbrs (H : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  H.filter fun f => f ≠ e ∧ (f ∩ e).Nonempty

/-- **Normalised volume** (Kang–Kelly–Kühn–Methuku–Osthus, Section 3). Let $V$ be a finite type with
$n = |V|$ elements, and let $W$ be a finite set of finite subsets of $V$. Its normalised volume is
the real number

$$\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} \Big/ \binom{n}{2},$$

which is $0$ when $n \le 1$ (division by zero gives zero). The paper writes $\mathrm{vol}_H(W)$ for
$W \subseteq H$; the value depends only on $W$ and $n$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
noncomputable def vol [Fintype V] (W : Finset (Finset V)) : ℝ :=
  (∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ)) / ((Fintype.card V).choose 2 : ℝ)

/-! ### Definitions 2.2 and 2.3 -/

/-- **$(\rho, \varepsilon)$-full hypergraph** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.2). Let
$V$ be a finite type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$, let
$\rho, \varepsilon$ be reals, and let $G = H^{(2)}$ be the graph of the edges of $H$ with exactly
two vertices. Then $H$ is *$(\rho, \varepsilon)$-full* if
$|\{u \in V : d_G(u) \ge (1 - \varepsilon) n\}| \ge (1 - 10\varepsilon) n$ and
$|\{v \in V : d_G(v) = n - 1\}| \ge (\rho - 15\varepsilon) n$. The paper assumes $H$ linear and
$\rho, \varepsilon \in (0, 1)$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.2)][kang2023efl]. -/
def IsFull [Fintype V] (H : Finset (Finset V)) (ρ ε : ℝ) : Prop :=
  (1 - 10 * ε) * (Fintype.card V : ℝ) ≤ ((highDeg (twoEdges id H) (1 - ε)).card : ℝ) ∧
    (ρ - 15 * ε) * (Fintype.card V : ℝ) ≤
      ((degEq (twoEdges id H) (Fintype.card V - 1)).card : ℝ)

/-- **Small edges** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.3). Let $H$ be a finite hypergraph
on a type $V$ and $r_1 \in \mathbb{N}$. Then $H_{\mathrm{small}} = \{e \in H : |e| \le r_1\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.3)][kang2023efl]. -/
def smallEdges (H : Finset (Finset V)) (r₁ : ℕ) : Finset (Finset V) :=
  H.filter fun e => e.card ≤ r₁

/-- **Medium edges** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.3). Let $H$ be a finite
hypergraph on a type $V$ and $r_1, r_0 \in \mathbb{N}$. Then
$H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$, which is empty when $r_0 \le r_1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.3)][kang2023efl]. -/
def mediumEdges (H : Finset (Finset V)) (r₁ r₀ : ℕ) : Finset (Finset V) :=
  H.filter fun e => r₁ < e.card ∧ e.card ≤ r₀

/-- **Large edges** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.3). Let $H$ be a finite hypergraph
on a type $V$ and $r_0 \in \mathbb{N}$. Then $H_{\mathrm{large}} = \{e \in H : |e| > r_0\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.3)][kang2023efl]. -/
def largeEdges (H : Finset (Finset V)) (r₀ : ℕ) : Finset (Finset V) :=
  H.filter fun e => r₀ < e.card

/- **Medium or large edges.** Let $H$ be a finite hypergraph on a type $V$ and
$r_1 \in \mathbb{N}$. This is the set $\{e \in H : |e| > r_1\}$, which equals
$H_{\mathrm{med}} \cup H_{\mathrm{large}}$ (Definition 2.3 of Kang–Kelly–Kühn–Methuku–Osthus)
whenever $r_1 \le r_0$. -/
def largerEdges (H : Finset (Finset V)) (r₁ : ℕ) : Finset (Finset V) :=
  H.filter fun e => r₁ < e.card

/-- **FPP-extremal edges** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.3). Let $V$ be a finite
type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$ and let $\delta$ be a real
number. Then $H_{\mathrm{ex}} = \{e \in H : \bigl||e| - \sqrt n\bigr| \le \delta \sqrt n\}$, the
edges with $|e| = (1 \pm \delta)\sqrt n$ in the paper's notation.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.3)][kang2023efl]. -/
noncomputable def extremalEdges [Fintype V] (H : Finset (Finset V)) (δ : ℝ) :
    Finset (Finset V) :=
  H.filter fun e => |(e.card : ℝ) - Real.sqrt (Fintype.card V)| ≤
    δ * Real.sqrt (Fintype.card V)

/-- **Huge edges** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.3). Let $V$ be a finite type with
$n = |V|$ elements, let $H$ be a finite hypergraph on $V$ and let $\beta$ be a real number. Then
$H_{\mathrm{huge}} = \{e \in H : |e| \ge \beta n / 4\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 2.3)][kang2023efl]. -/
noncomputable def hugeEdges [Fintype V] (H : Finset (Finset V)) (β : ℝ) : Finset (Finset V) :=
  H.filter fun e => β * (Fintype.card V : ℝ) / 4 ≤ (e.card : ℝ)

/-! ### Orderings, colourings and useful pairs (Sections 5 and 6) -/

/-- **Backward degree** (Kang–Kelly–Kühn–Methuku–Osthus, Section 6.1). Let $H$ be a finite
hypergraph on a type $V$, let $\mathrm{rk}$ map the finite subsets of $V$ to $\mathbb{N}$, and let
$e \subseteq V$ be finite. The backward degree of $e$ is the number of edges $f \in H$ with
$f \ne e$, $f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$. When $\mathrm{rk}$ is
injective on $H$ it orders the edges linearly, and this is the number of neighbours of $e$ that
precede it, as in the paper.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 6.1)][kang2023efl]. -/
def predDeg (H : Finset (Finset V)) (rk : Finset V → ℕ) (e : Finset V) : ℕ :=
  (H.filter fun f => f ≠ e ∧ (f ∩ e).Nonempty ∧ rk f < rk e).card

/-- **Colour class.** Let $H$ be a finite hypergraph on a type $V$, let $\varphi$ map the finite
subsets of $V$ to colours, and let $i$ be a colour. Then
$\varphi^{-1}(i) = \{e \in H : \varphi(e) = i\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def colorClass {α : Type*} [DecidableEq α] (H : Finset (Finset V)) (c : Finset V → α)
    (i : α) : Finset (Finset V) :=
  H.filter fun e => c e = i

/-- **$\alpha$-bounded colouring** (Kang–Kelly–Kühn–Methuku–Osthus, Section 6.3). Let $V$ be a
finite type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$, let $\varphi$ map the
finite subsets of $V$ to colours, and let $\alpha$ be a real number. Then $\varphi$ is
*$\alpha$-bounded* on $H$ if every colour $i$ satisfies $|\varphi^{-1}(i)| \le 1$ or
$|V(\varphi^{-1}(i))| \le \alpha n$: it is assigned to at most one edge of $H$, or the edges of $H$
of colour $i$ together cover at most $\alpha n$ vertices. The paper defines this for proper edge
colourings and $\alpha \in (0, 1)$; this definition does not assume either.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 6.3)][kang2023efl]. -/
def IsBoundedColoring [Fintype V] {α : Type*} [DecidableEq α] (H : Finset (Finset V))
    (c : Finset V → α) (a : ℝ) : Prop :=
  ∀ i, (colorClass H c i).card ≤ 1 ∨
    ((covered id (colorClass H c i)).card : ℝ) ≤ a * Fintype.card V

/-- **Useful pair** (Kang–Kelly–Kühn–Methuku–Osthus, Section 5). Let $V$ be a finite type with
$n = |V|$ elements, let $H$ be a finite hypergraph on $V$ and let $e, f \subseteq V$ be finite. Then
$(e, f)$ is a *useful pair* of $H$ if $e, f \in H$, $e \ne f$, $e \cap f \ne \emptyset$ and
$|N_H(e) \cap N_H(f)| + 2 \le n$, that is, $|N_H(e) \cap N_H(f)| \le n - 2$ with $n \ge 2$. Here
$N_H(e) = \{g \in H : g \ne e,\ g \cap e \ne \emptyset\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 5, before Proposition 5.3)][kang2023efl]. -/
def IsUsefulPair [Fintype V] (H : Finset (Finset V)) (e f : Finset V) : Prop :=
  e ∈ H ∧ f ∈ H ∧ e ≠ f ∧ (e ∩ f).Nonempty ∧
    (nbrs H e ∩ nbrs H f).card + 2 ≤ Fintype.card V

/-! ### Regularity, typicality and absorbers (Sections 7 and 9) -/

/-- **Typicality** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.1). Let $V$ be a finite type with
$n = |V|$ elements, let $R$ and $G$ be finite sets of finite subsets of $V$, let $\mathcal V$ be a
finite family of finite subsets of $V$, and let $\rho, \gamma$ be reals. Then $R$ is
*$(\rho, \gamma, G)$-typical* with respect to $\mathcal V$ if for every $X \in \mathcal V$ and every
$v \in V$

$$\bigl||N_R(v) \cap X| - \rho |N_G(v) \cap X|\bigr| \le \gamma n \quad\text{and}\quad
\bigl||N_R(v) \setminus X| - \rho |N_G(v) \setminus X|\bigr| \le \gamma n,$$

written $|N_R(v) \cap X| = \rho |N_G(v) \cap X| \pm \gamma n$ (and likewise) in the paper. The paper
assumes $G$ is a graph, $R \subseteq E(G)$ and $\rho, \gamma \in (0, 1)$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.1)][kang2023efl]. -/
def IsTypical [Fintype V] (R G 𝒱 : Finset (Finset V)) (ρ γ : ℝ) : Prop :=
  ∀ X ∈ 𝒱, ∀ v, |((nbr R v ∩ X).card : ℝ) - ρ * (nbr G v ∩ X).card| ≤
      γ * Fintype.card V ∧
    |((nbr R v \ X).card : ℝ) - ρ * (nbr G v \ X).card| ≤ γ * Fintype.card V

/-- **Upper regularity** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.1). Let $V$ be a finite type
with $n = |V|$ elements, let $R$ and $G$ be finite sets of finite subsets of $V$, and let
$\rho, \xi$ be reals. Then $R$ is *upper $(\rho, \xi, G)$-regular* if every pair of disjoint finite
sets $S, T \subseteq V$ with $|S|, |T| \ge \xi n$ satisfies

$$e_{G \cap R}(S, T) \le \rho\, e_G(S, T) + \xi |S||T|,$$

where $e_X(S, T)$ counts the pairs $(s, t) \in S \times T$ with $\{s, t\} \in X$; for a graph $G$
the left side is the paper's $|E_G(S, T) \cap R|$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.1)][kang2023efl]. -/
def IsUpperReg [Fintype V] (R G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S T : Finset V, Disjoint S T → ξ * Fintype.card V ≤ S.card → ξ * Fintype.card V ≤ T.card →
    (eBetween (G ∩ R) S T : ℝ) ≤ ρ * eBetween G S T + ξ * S.card * T.card

/-- **Upper regular graph** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.1). Let $X$ be a finite
subset of a type $V$, let $G$ be a finite set of finite subsets of $V$, and let $\rho, \xi$ be
reals. Then $G$ is *upper $(\rho, \xi)$-regular on $X$* if $e_G(S, T) \le (\rho + \xi)|S||T|$ for
all disjoint $S, T \subseteq X$ with $|S|, |T| \ge \xi |X|$, where $e_G(S, T)$ counts the pairs
$(s, t) \in S \times T$ with $\{s, t\} \in G$. The paper's upper $(\rho, \xi)$-regular graph on the
vertex set $X$ is this condition for its edge set.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.1)][kang2023efl]. -/
def IsUpperRegGraphOn (X : Finset V) (G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S ⊆ X, ∀ T ⊆ X, Disjoint S T → ξ * X.card ≤ S.card → ξ * X.card ≤ T.card →
    (eBetween G S T : ℝ) ≤ (ρ + ξ) * S.card * T.card

/-- **Lower regularity** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 9.3). Let $V$ be a finite type
with $n = |V|$ elements, let $R$ and $G$ be finite sets of finite subsets of $V$, and let
$\rho, \xi$ be reals. Then $R$ is *lower $(\rho, \xi, G)$-regular* if every pair of disjoint finite
sets $S, T \subseteq V$ with $|S|, |T| \ge \xi n$ satisfies

$$e_{G \cap R}(S, T) \ge \rho\, e_G(S, T) - \xi |S||T|,$$

where $e_X(S, T)$ counts the pairs $(s, t) \in S \times T$ with $\{s, t\} \in X$; for a graph $G$
the left side is the paper's $|E_G(S, T) \cap R|$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 9.3)][kang2023efl]. -/
def IsLowerReg [Fintype V] (R G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S T : Finset V, Disjoint S T → ξ * Fintype.card V ≤ S.card → ξ * Fintype.card V ≤ T.card →
    ρ * eBetween G S T - ξ * S.card * T.card ≤ (eBetween (G ∩ R) S T : ℝ)

/-- **Lower regular graph** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 9.3). Let $X$ be a finite
subset of a type $V$, let $G$ be a finite set of finite subsets of $V$, and let $\rho, \xi$ be
reals. Then $G$ is *lower $(\rho, \xi)$-regular on $X$* if $e_G(S, T) \ge (\rho - \xi)|S||T|$ for
all disjoint $S, T \subseteq X$ with $|S|, |T| \ge \xi |X|$, where $e_G(S, T)$ counts the pairs
$(s, t) \in S \times T$ with $\{s, t\} \in G$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 9.3)][kang2023efl]. -/
def IsLowerRegGraphOn (X : Finset V) (G : Finset (Finset V)) (ρ ξ : ℝ) : Prop :=
  ∀ S ⊆ X, ∀ T ⊆ X, Disjoint S T → ξ * X.card ≤ S.card → ξ * X.card ≤ T.card →
    (ρ - ξ) * S.card * T.card ≤ (eBetween G S T : ℝ)

/-- **The vertex set $U$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5). Let $V$ be a finite
type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on $V$: a finite
index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Let $\varepsilon$ be a real
number and $G = H^{(2)}$ the graph of the edges with exactly two vertices. Then
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
noncomputable def nearFullVerts [Fintype V] (E : ι → Finset V) (s : Finset ι) (ε : ℝ) :
    Finset V :=
  highDeg (twoEdges E s) (1 - ε)

/-- **The graph $G'$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.2). Let $V$ be a finite type
with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on $V$: a finite index
set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Let $\varepsilon$ be a real number,
$G = H^{(2)}$ the graph of the edges with exactly two vertices, and
$U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Then $G'$ is the set of edges of $G$ that meet
$U$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.2)][kang2023efl]. -/
noncomputable def nearFullGraph [Fintype V] (E : ι → Finset V) (s : Finset ι) (ε : ℝ) :
    Finset (Finset V) :=
  (twoEdges E s).filter fun e => (e ∩ nearFullVerts E s ε).Nonempty

/-- **Absorber** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.2). Let $V$ be a finite type with
$n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on $V$: a finite index set
$s$ and a finite set $E_i \subseteq V$ for every index $i$. Write $G = H^{(2)}$ for the graph of its
edges with exactly two vertices,
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$, and $G'$ for the
graph of the edges of $G$ that meet $U$. Let $\mathcal V$ be a finite family of
finite subsets of $V$, let $R$ be a finite set of finite subsets of $V$, and let
$\rho, \gamma, \xi, \varepsilon$ be reals. Then $R$ is a
*$(\rho, \gamma, \xi, \varepsilon)$-absorber* for $\mathcal V$ if (i) $R \subseteq E(G')$, (ii) $R$
is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$, and (iii) $R$ is upper
$(\rho, \xi, G')$-regular (Definition 7.1). The paper assumes $H$ linear and all parameters in
$(0, 1)$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.2)][kang2023efl]. -/
def IsAbsorber [Fintype V] (E : ι → Finset V) (s : Finset ι) (𝒱 R : Finset (Finset V))
    (ρ γ ξ ε : ℝ) : Prop :=
  R ⊆ nearFullGraph E s ε ∧ IsTypical R (nearFullGraph E s ε) 𝒱 ρ γ ∧
    IsUpperReg R (nearFullGraph E s ε) ρ ξ

/-- **Pseudorandom set of indices** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.4). Let $V$ be a
finite type with $n = |V|$ elements, let $(E_i)_i$ be a family of finite subsets of $V$, indexed by
a type $\iota$, let $M$ be a finite set of indices, let $\mathcal F$ be a finite family of finite
subsets of $V$, and let $\gamma, \kappa$ be reals. Then $M$ is *$(\gamma, \kappa)$-pseudorandom*
with respect to $\mathcal F$ if every $S \in \mathcal F$ satisfies
$\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le \kappa n$, the paper's
$|S \setminus V(M)| = \gamma |S| \pm \kappa n$, where $V(M) = \bigcup_{i \in M} E_i$. The paper
requires $M$ to be a matching; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.4)][kang2023efl]. -/
def IsPseudorandom [Fintype V] (E : ι → Finset V) (M : Finset ι) (F : Finset (Finset V))
    (γ κ : ℝ) : Prop :=
  ∀ S ∈ F, |((S \ covered E M).card : ℝ) - γ * S.card| ≤ κ * Fintype.card V

/-- **The family $\mathcal F(R)$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5). Let $V$ be a
finite type, let $R$ be a finite set of finite subsets of $V$, and let $U \subseteq V$ be finite.
Then $\mathcal F(R) = \{N_R(u) \cap U : u \in U\} \cup \{N_R(u) \setminus U : u \in U\}$, where
$N_R(u) = \{w \in V : \{w, u\} \in R\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
def absorptionFamily [Fintype V] (R : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  U.image (fun u => nbr R u ∩ U) ∪ U.image (fun u => nbr R u \ U)

/-- **Common part of absorbability** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5, (AB1) and
(AB2)). Let $V$ be a finite type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a
multi-hypergraph on $V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index
$i$. Write $G = H^{(2)}$ for the graph of its edges with exactly two vertices and
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Let $M$ be a finite
set of indices, let $R$ be a finite set of finite subsets of $V$, let $S \subseteq V$ be finite, and
write $V(M) = \bigcup_{i \in M} E_i$. Let $\mathcal V$ be a finite family of finite subsets of $V$
and $\rho, \varepsilon, \gamma, \xi$ reals. The common part holds if $S \subseteq U$,
$R \subseteq E(G)$, $M \subseteq s$ is a matching, $U \in \mathcal V$, $V \in \mathcal V$, $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$ (Definition 7.2), and no $i \in M$
has $E_i \in R$, so $M \subseteq H \setminus R$. The paper's (AB1) asks for some such $\mathcal V$;
here $\mathcal V$ is given.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
def AbsorbableBase [Fintype V] (E : ι → Finset V) (s M : Finset ι) (R : Finset (Finset V))
    (S : Finset V) (𝒱 : Finset (Finset V)) (ρ ε γ ξ : ℝ) : Prop :=
  S ⊆ nearFullVerts E s ε ∧ R ⊆ twoEdges E s ∧ M ⊆ s ∧ IsMatchingFam E M ∧
    nearFullVerts E s ε ∈ 𝒱 ∧ univ ∈ 𝒱 ∧ IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε ∧
    ∀ i ∈ M, E i ∉ R

/-- **Absorbable by pseudorandomness** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5, (AB3)(i)).
Let $V$ be a finite type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a
multi-hypergraph on $V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index
$i$. Write $G = H^{(2)}$ for the graph of its edges with exactly two vertices and
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Let $M$ be a finite
set of indices, let $R$ be a finite set of finite subsets of $V$, let $S \subseteq V$ be finite, and
write $V(M) = \bigcup_{i \in M} E_i$. Let $\rho, \varepsilon, \gamma, \kappa, \xi$ be reals. Then
$(H, M, R, S)$ is *absorbable by pseudorandomness* if, for some finite family $\mathcal V$ of finite
subsets of $V$, the common part of absorbability ($S \subseteq U$, $R \subseteq E(G)$,
$M \subseteq s$ a matching, $U, V \in \mathcal V$, $R$ a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$, $M \subseteq H \setminus R$) holds
and $M$ is $(\gamma, \kappa)$-pseudorandom with respect to $\mathcal F(R) \cup \{U, S\}$ (Definition
7.4). The paper assumes $H$ linear and all parameters in $(0, 1)$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
def AbsorbableByPseudorandomness [Fintype V] (E : ι → Finset V) (s M : Finset ι)
    (R : Finset (Finset V)) (S : Finset V) (ρ ε γ κ ξ : ℝ) : Prop :=
  ∃ 𝒱, AbsorbableBase E s M R S 𝒱 ρ ε γ ξ ∧
    IsPseudorandom E M
      (insert (nearFullVerts E s ε) (insert S (absorptionFamily R (nearFullVerts E s ε)))) γ κ

/-- **Absorbable by smallness** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5, (AB3)(ii)). Let $V$
be a finite type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on
$V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Write
$G = H^{(2)}$ for the graph of its edges with exactly two vertices and
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Let $M$ be a finite
set of indices, let $R$ be a finite set of finite subsets of $V$, let $S \subseteq V$ be finite, and
write $V(M) = \bigcup_{i \in M} E_i$. Let $\rho, \varepsilon, \gamma, \xi$ be reals. Then
$(H, M, R, S)$ is *absorbable by smallness* if, for some finite family $\mathcal V$ of finite
subsets of $V$, the common part of absorbability ($S \subseteq U$, $R \subseteq E(G)$,
$M \subseteq s$ a matching, $U, V \in \mathcal V$, $R$ a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$, $M \subseteq H \setminus R$) holds
and $|V(M)| \le \gamma n$. The paper assumes $H$ linear and all parameters in $(0, 1)$; this
definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
def AbsorbableBySmallness [Fintype V] (E : ι → Finset V) (s M : Finset ι)
    (R : Finset (Finset V)) (S : Finset V) (ρ ε γ ξ : ℝ) : Prop :=
  ∃ 𝒱, AbsorbableBase E s M R S 𝒱 ρ ε γ ξ ∧
    ((covered E M).card : ℝ) ≤ γ * Fintype.card V

/-- **Absorbable by typicality** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5, (AB3)(iii)). Let
$V$ be a finite type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on
$V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Write
$G = H^{(2)}$ for the graph of its edges with exactly two vertices and
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Let $M$ be a finite
set of indices, let $R$ be a finite set of finite subsets of $V$, let $S \subseteq V$ be finite, and
write $V(M) = \bigcup_{i \in M} E_i$. Let $\rho, \varepsilon, \gamma, \xi$ be reals. Then
$(H, M, R, S)$ is *absorbable by typicality* if, for some finite family $\mathcal V$ of finite
subsets of $V$, the common part of absorbability ($S \subseteq U$, $R \subseteq E(G)$,
$M \subseteq s$ a matching, $U, V \in \mathcal V$, $R$ a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$, $M \subseteq H \setminus R$) holds,
$|V(M) \cap U| \le \varepsilon n$, and $U \cup V(M) \in \mathcal V$ and
$U \setminus V(M) \in \mathcal V$. The paper assumes $H$ linear and all parameters in $(0, 1)$; this
definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
def AbsorbableByTypicality [Fintype V] (E : ι → Finset V) (s M : Finset ι)
    (R : Finset (Finset V)) (S : Finset V) (ρ ε γ ξ : ℝ) : Prop :=
  ∃ 𝒱, AbsorbableBase E s M R S 𝒱 ρ ε γ ξ ∧
    ((covered E M ∩ nearFullVerts E s ε).card : ℝ) ≤ ε * Fintype.card V ∧
    nearFullVerts E s ε ∪ covered E M ∈ 𝒱 ∧ nearFullVerts E s ε \ covered E M ∈ 𝒱

/-- **Absorbable matching** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.5). Let $V$ be a finite
type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on $V$: a finite
index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Write $G = H^{(2)}$ for the
graph of its edges with exactly two vertices and
$U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Let $M$ be a finite
set of indices, let $R$ be a finite set of finite subsets of $V$, let $S \subseteq V$ be finite, and
write $V(M) = \bigcup_{i \in M} E_i$. Let $\rho, \varepsilon, \gamma, \kappa, \xi$ be reals. Then
$(H, M, R, S)$ is *$(\rho, \varepsilon, \gamma, \kappa, \xi)$-absorbable* if it is absorbable by
pseudorandomness, by smallness or by typicality. Equivalently, for some finite family $\mathcal V$
of finite subsets of $V$: (AB1) $U, V \in \mathcal V$ and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V$; (AB2) $M \subseteq s$ is a matching
and $E_i \notin R$ for $i \in M$; $S \subseteq U$ and $R \subseteq E(G)$; and (AB3) one or more of
(i) $M$ is $(\gamma, \kappa)$-pseudorandom with respect to $\mathcal F(R) \cup \{U, S\}$, (ii)
$|V(M)| \le \gamma n$, or (iii) $|V(M) \cap U| \le \varepsilon n$ and
$U \cup V(M), U \setminus V(M) \in \mathcal V$. The paper assumes $H$ linear and all parameters in
$(0, 1)$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.5)][kang2023efl]. -/
def Absorbable [Fintype V] (E : ι → Finset V) (s M : Finset ι) (R : Finset (Finset V))
    (S : Finset V) (ρ ε γ κ ξ : ℝ) : Prop :=
  AbsorbableByPseudorandomness E s M R S ρ ε γ κ ξ ∨ AbsorbableBySmallness E s M R S ρ ε γ ξ ∨
    AbsorbableByTypicality E s M R S ρ ε γ ξ

/-- **Difficult matching** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 7.10). Let $V$ be a finite
type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on $V$: a finite
index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Let $\varepsilon$ be a real
number, $G = H^{(2)}$ and $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. A finite set $M$ of
indices is *difficult* if $|V \setminus U| \ge 2$ and
$3|V \setminus U| \le 4|(V \setminus U) \cap V(M)|$, where $V(M) = \bigcup_{i \in M} E_i$: $M$
covers at least three quarters of the vertices outside $U$. The paper defines this for matchings;
this definition does not require $M$ to be one.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 7.10)][kang2023efl]. -/
def IsDifficult [Fintype V] (E : ι → Finset V) (s : Finset ι) (ε : ℝ) (M : Finset ι) : Prop :=
  2 ≤ (univ \ nearFullVerts E s ε).card ∧
    3 * (univ \ nearFullVerts E s ε).card ≤
      4 * ((univ \ nearFullVerts E s ε) ∩ covered E M).card

/-! ### Reservoirs and the regularised multi-hypergraph (Section 10) -/

/-- **Pseudorandom reservoir** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.1). Let $V$ be a
finite type with $n = |V|$ elements, and let $H$ be a finite hypergraph on $V$, regarded as the
multi-hypergraph indexed by its own edges. Write $G = H^{(2)}$ for the graph of its edges with
exactly two vertices, $U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$,
and $G'$ for the graph of the edges of $G$ that meet $U$. Let $\mathcal V$ be a
finite family of finite subsets of $V$ and let $\rho, \xi, \varepsilon$ be reals. A finite set
$R_{\mathrm{res}}$ of finite subsets of $V$ is a
*$(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir* if
$R_{\mathrm{res}} \subseteq E(G)$, (P1) every $v \in V$ satisfies
$|d_{R_{\mathrm{res}}}(v) - \rho\, d_G(v)| \le \xi n$, and (P2) $R_{\mathrm{res}} \cap E(G')$ is a
$(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$ (Definition 7.2). The paper assumes $H$
linear and all parameters in $(0, 1)$; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.1)][kang2023efl]. -/
def IsPseudorandomReservoir [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  Rres ⊆ twoEdges id H ∧
    (∀ v, |(degree Rres v : ℝ) - ρ * degree (twoEdges id H) v| ≤ ξ * Fintype.card V) ∧
    IsAbsorber id H 𝒱 (Rres ∩ nearFullGraph id H ε) ρ ξ ξ ε

/-- **Regularising reservoir** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.1). Let $V$ be a
finite type with $n = |V|$ elements, and let $H$ be a finite hypergraph on $V$, regarded as the
multi-hypergraph indexed by its own edges. Write $G = H^{(2)}$ for the graph of its edges with
exactly two vertices, $U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$,
and $G'$ for the graph of the edges of $G$ that meet $U$. Let $\mathcal V$ be a
finite family of finite subsets of $V$ and let $\rho, \xi, \varepsilon$ be reals. For finite sets
$R_{\mathrm{abs}}, R_{\mathrm{reg}}$ of finite subsets of $V$, $R_{\mathrm{reg}}$ is a
*$(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir* if
$R_{\mathrm{abs}}$ is a $(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$,
$R_{\mathrm{reg}} \subseteq E(G) \setminus R_{\mathrm{abs}}$, and
$R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ satisfies (R1)
$|d_{R_{\mathrm{res}}}(v) - \rho\, d_G(v)| \le \xi n$ for every $v \in U$ and (R2)
$\max(\rho\, d_G(w), (\rho - 20\varepsilon) n) \le d_{R_{\mathrm{res}}}(w)$ and
$d_{R_{\mathrm{res}}}(w) \le \rho (1 - \varepsilon) n + \xi n$ for every $w \in V \setminus U$. In
the paper the absorber property of $R_{\mathrm{abs}}$ is a standing assumption; here it is part of
the definition. The paper assumes $H$ linear and all parameters in $(0, 1)$; this definition does
not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.1)][kang2023efl]. -/
def IsRegularisingReservoir [Fintype V] (H 𝒱 Rabs Rreg : Finset (Finset V)) (ρ ξ ε : ℝ) :
    Prop :=
  IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε ∧ Rreg ⊆ twoEdges id H \ Rabs ∧
    (∀ v ∈ nearFullVerts id H ε, |(degree (Rabs ∪ Rreg) v : ℝ) -
      ρ * degree (twoEdges id H) v| ≤ ξ * Fintype.card V) ∧
    ∀ w ∉ nearFullVerts id H ε,
      max (ρ * degree (twoEdges id H) w) ((ρ - 20 * ε) * Fintype.card V) ≤
          (degree (Rabs ∪ Rreg) w : ℝ) ∧
        (degree (Rabs ∪ Rreg) w : ℝ) ≤ ρ * (1 - ε) * Fintype.card V + ξ * Fintype.card V

/-- **Reservoir of Type $A_1$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.2). Let $V$ be a
finite type with $n = |V|$ elements, and let $H$ be a finite hypergraph on $V$, regarded as the
multi-hypergraph indexed by its own edges. Write $G = H^{(2)}$ for the graph of its edges with
exactly two vertices, $U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$,
and $G'$ for the graph of the edges of $G$ that meet $U$. Let $\mathcal V$ be a
finite family of finite subsets of $V$ and let $\rho, \xi, \varepsilon$ be reals. A finite set
$R_{\mathrm{res}}$ of finite subsets of $V$ is a *$(\rho, \xi, \varepsilon, \mathcal V)$-reservoir
of Type $A_1$* if it is a $(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir (Definition
10.1): $R_{\mathrm{res}} \subseteq E(G)$, $|d_{R_{\mathrm{res}}}(v) - \rho\, d_G(v)| \le \xi n$ for
every $v \in V$, and $R_{\mathrm{res}} \cap E(G')$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for
$\mathcal V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.2)][kang2023efl]. -/
def IsReservoirA1 [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  IsPseudorandomReservoir H 𝒱 Rres ρ ξ ε

/-- **Reservoir of Type $A_2$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.2). Let $V$ be a
finite type with $n = |V|$ elements, and let $H$ be a finite hypergraph on $V$, regarded as the
multi-hypergraph indexed by its own edges. Write $G = H^{(2)}$ for the graph of its edges with
exactly two vertices, $U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$,
and $G'$ for the graph of the edges of $G$ that meet $U$. Let $\mathcal V$ be a
finite family of finite subsets of $V$ and let $\rho, \xi, \varepsilon$ be reals. A finite set
$R_{\mathrm{res}}$ of finite subsets of $V$ is a *$(\rho, \xi, \varepsilon, \mathcal V)$-reservoir
of Type $A_2$* if $R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ for some finite sets
$R_{\mathrm{abs}}, R_{\mathrm{reg}}$ of finite subsets of $V$ such that $R_{\mathrm{abs}}$ is a
$(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$ that is lower
$(\rho/2, \xi, G')$-regular (Definition 9.3), and $R_{\mathrm{reg}}$ is a
$(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir (Definition 10.1).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.2)][kang2023efl]. -/
def IsReservoirA2 [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  ∃ Rabs Rreg, Rres = Rabs ∪ Rreg ∧ IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε ∧
    IsLowerReg Rabs (nearFullGraph id H ε) (ρ / 2) ξ ∧
    IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε

/-- **Reservoir of Type $B$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.2). Let $V$ be a finite
type with $n = |V|$ elements, and let $H$ be a finite hypergraph on $V$, regarded as the
multi-hypergraph indexed by its own edges. Write $G = H^{(2)}$ for the graph of its edges with
exactly two vertices, $U = V^{(1-\varepsilon)}_+(G) = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$,
and $G'$ for the graph of the edges of $G$ that meet $U$. Let $\mathcal V$ be a
finite family of finite subsets of $V$ and let $\rho, \xi, \varepsilon$ be reals. A finite set
$R_{\mathrm{res}}$ of finite subsets of $V$ is a *$(\rho, \xi, \varepsilon, \mathcal V)$-reservoir
of Type $B$* if it is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$ (Definition 7.2);
in particular $R_{\mathrm{res}} \subseteq E(G') \subseteq E(G)$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.2)][kang2023efl]. -/
def IsReservoirB [Fintype V] (H 𝒱 Rres : Finset (Finset V)) (ρ ξ ε : ℝ) : Prop :=
  IsAbsorber id H 𝒱 Rres ρ ξ ξ ε

/-- **Edges of the regularised multi-hypergraph** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.5).
Let $V$ be a type. The indices of $H_{\mathrm{reg}}$ are of two kinds: a finite set $e \subseteq V$,
which stands for the edge $e$ itself, and a pair $(w, k) \in V \times \mathbb{N}$, which stands for
the singleton edge $\{w\}$ (its $k$-th added copy). This map sends each index to its edge.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.5)][kang2023efl]. -/
def regEdge : Finset V ⊕ (V × ℕ) → Finset V :=
  Sum.elim id fun p => {p.1}

/-- **Index set of $H_{\mathrm{reg}}$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 10.5). Let $V$
be a finite type with $n = |V|$ elements, and let $H$ be a finite hypergraph on $V$. The index set
consists of the edges $e \in H$ and the pairs $(w, k)$ with $w \in V$ and $k < n - 3 - d_H(w)$,
where natural-number subtraction is truncated at $0$. With the edge map above, $H_{\mathrm{reg}}$ is
$H$ together with $\max(0, n - 3 - d_H(w))$ copies of the singleton edge $\{w\}$ at each $w \in V$.
The paper assumes $H$ linear; this definition does not.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.5)][kang2023efl]. -/
def regIndex [Fintype V] (H : Finset (Finset V)) : Finset (Finset V ⊕ (V × ℕ)) :=
  H.disjSum ((univ ×ˢ range (Fintype.card V)).filter fun p =>
    p.2 < Fintype.card V - 3 - degree H p.1)

/-! ### Colourings of medium and large edges (Theorem 6.1, Definition 11.1) -/

/-- **Type A colouring** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 6.1, (6.1:a)). Let $V$ be a finite
type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$, let $r_1, r_0 \in \mathbb{N}$,
let $\beta, \gamma_1, \sigma$ be reals, and let $c$ map the finite subsets of $V$ to
$[n] = \{0, \dots, n-1\}$. Medium and huge edges are
$H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$ and
$H_{\mathrm{huge}} = \{e \in H : |e| \ge \beta n / 4\}$, and the colour class $c^{-1}(i)$ is the set
of edges of $H$ of colour $i$. The map $c$ is a *Type A colouring* of $H$ if $c$ colours the edges
of $H$ properly, the edges of $H$ receive at most $(1 - \sigma) n$ distinct colours, (i) no other
edge of $H$ has the colour of a huge edge, and there is a set
$C_{\mathrm{med}} \subseteq [n]$ with $|C_{\mathrm{med}}| \le \gamma_1 n$ such that (ii) every
medium edge has its colour in $C_{\mathrm{med}}$ and $|V(c^{-1}(i))| \le \gamma_1 n$ for every
$i \in C_{\mathrm{med}}$, and (iii) $|V(c^{-1}(i))| \le \beta n$ for every colour
$i \notin C_{\mathrm{med}}$ assigned to no huge edge. Here $V(c^{-1}(i))$ is the set of vertices
covered by the edges of colour $i$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 6.1, (6.1:a))][kang2023efl]. -/
def IsTypeAColoring [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ σ : ℝ)
    (c : Finset V → Fin (Fintype.card V)) : Prop :=
  IsProperEdgeColoring H c ∧ ((H.image c).card : ℝ) ≤ (1 - σ) * Fintype.card V ∧
    (∀ e ∈ hugeEdges H β, ∀ f ∈ H, f ≠ e → c f ≠ c e) ∧
    ∃ Cmed : Finset (Fin (Fintype.card V)), (Cmed.card : ℝ) ≤ γ₁ * Fintype.card V ∧
      (∀ e ∈ mediumEdges H r₁ r₀, c e ∈ Cmed) ∧
      (∀ i ∈ Cmed, ((covered id (colorClass H c i)).card : ℝ) ≤ γ₁ * Fintype.card V) ∧
      ∀ i ∉ Cmed, (∀ e ∈ hugeEdges H β, c e ≠ i) →
        ((covered id (colorClass H c i)).card : ℝ) ≤ β * Fintype.card V

/-- **Type B colouring** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 6.1, (6.1:b)). Let $V$ be a finite
type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$, let $r_1, r_0 \in \mathbb{N}$,
let $\beta, \gamma_1, \delta, \gamma_2$ be reals, and let $c$ map the finite subsets of $V$ to
$[n] = \{0, \dots, n-1\}$. Medium and huge edges are
$H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$ and
$H_{\mathrm{huge}} = \{e \in H : |e| \ge \beta n / 4\}$, and the colour class $c^{-1}(i)$ is the set
of edges of $H$ of colour $i$. The map $c$ is a *Type B colouring* of $H$ if the FPP-extremal edges
$H_{\mathrm{ex}} = \{e \in H : \bigl||e| - \sqrt n\bigr| \le \delta\sqrt n\}$ have normalised volume
$\mathrm{vol}(H_{\mathrm{ex}}) \ge 1 - \delta$, $c$ colours the edges of $H$ properly, (i)
$|V(c^{-1}(c(e)))| \le \delta n$ for every huge edge $e$, and there is a set
$C_{\mathrm{med}} \subseteq [n]$ with $|C_{\mathrm{med}}| \le \gamma_2 n$ such that (ii) every
medium edge has its colour in $C_{\mathrm{med}}$ and $|V(c^{-1}(i))| \le \gamma_1 n$ for every
$i \in C_{\mathrm{med}}$, and (iii) $|V(c^{-1}(i))| \le \beta n$ for every colour
$i \notin C_{\mathrm{med}}$ assigned to no huge edge. Here $V(c^{-1}(i))$ is the set of vertices
covered by the edges of colour $i$. The paper only needs FPP-extremal edges of total volume $\ge 1 -
\delta$ to exist; this definition asks it of the set $H_{\mathrm{ex}}$ of all of them.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 6.1, (6.1:b))][kang2023efl]. -/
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

/-- **$(H, \varphi)$ of Type $A_1$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 11.1). Let $V$ be a
finite type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$, let
$r_1, r_0 \in \mathbb{N}$, let $\beta, \gamma_1, \sigma, \rho, \varepsilon$ be reals, and let
$\varphi$ map the finite subsets of $V$ to $[n] = \{0, \dots, n-1\}$. Then $(H, \varphi)$ is *of
Type $A_1$* if $\varphi$ is a Type A colouring (Theorem 6.1, (6.1:a), with parameters
$r_1, r_0, \beta, \gamma_1, \sigma$) of $\{e \in H : |e| > r_1\}$, which is
$H_{\mathrm{med}} \cup H_{\mathrm{large}}$ when $r_1 \le r_0$, and $H$ is not
$(\rho, \varepsilon)$-full (Definition 2.2).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 11.1)][kang2023efl]. -/
def IsTypeA1 [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ σ ρ ε : ℝ)
    (φ : Finset V → Fin (Fintype.card V)) : Prop :=
  IsTypeAColoring (largerEdges H r₁) r₁ r₀ β γ₁ σ φ ∧ ¬ IsFull H ρ ε

/-- **$(H, \varphi)$ of Type $A_2$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 11.1). Let $V$ be a
finite type with $n = |V|$ elements, let $H$ be a finite hypergraph on $V$, let
$r_1, r_0 \in \mathbb{N}$, let $\beta, \gamma_1, \sigma, \rho, \varepsilon$ be reals, and let
$\varphi$ map the finite subsets of $V$ to $[n] = \{0, \dots, n-1\}$. Then $(H, \varphi)$ is *of
Type $A_2$* if $\varphi$ is a Type A colouring (Theorem 6.1, (6.1:a), with parameters
$r_1, r_0, \beta, \gamma_1, \sigma$) of $\{e \in H : |e| > r_1\}$, which is
$H_{\mathrm{med}} \cup H_{\mathrm{large}}$ when $r_1 \le r_0$, and $H$ is $(\rho, \varepsilon)$-full
(Definition 2.2).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 11.1)][kang2023efl]. -/
def IsTypeA2 [Fintype V] (H : Finset (Finset V)) (r₁ r₀ : ℕ) (β γ₁ σ ρ ε : ℝ)
    (φ : Finset V → Fin (Fintype.card V)) : Prop :=
  IsTypeAColoring (largerEdges H r₁) r₁ r₀ β γ₁ σ φ ∧ IsFull H ρ ε

/-! ### Basic API -/

-- A simple hypergraph is linear as a multi-hypergraph exactly when it is linear.
@[simp] theorem isLinearFam_id {H : Finset (Finset V)} : IsLinearFam id H ↔ IsLinear H :=
  Iff.rfl

-- A sub-multi-hypergraph of a linear multi-hypergraph is linear.
theorem IsLinearFam.mono {E : ι → Finset V} {s s' : Finset ι} (h : IsLinearFam E s)
    (hs : s' ⊆ s) : IsLinearFam E s' :=
  fun i hi j hj hij => h i (hs hi) j (hs hj) hij

-- In a linear multi-hypergraph, an edge with at least two vertices has a single index.
theorem IsLinearFam.eq_of_eq {E : ι → Finset V} {s : Finset ι} (h : IsLinearFam E s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (heq : E i = E j) (h2 : 2 ≤ (E i).card) : i = j := by
  by_contra hne
  have h1 := h i hi j hj hne
  rw [heq, Finset.inter_self] at h1
  rw [heq] at h2
  omega

-- The multi-hypergraph degree of a simple hypergraph is its degree.
@[simp] theorem mdegree_id {H : Finset (Finset V)} {v : V} : mdegree id H v = degree H v :=
  rfl

-- $e \in H^{(2)}$ iff $e = E_i$ for some $i \in s$ with $|E_i| = 2$.
theorem mem_twoEdges {E : ι → Finset V} {s : Finset ι} {e : Finset V} :
    e ∈ twoEdges E s ↔ ∃ i ∈ s, (E i).card = 2 ∧ E i = e := by
  simp [twoEdges, and_assoc]

-- Every edge of $H^{(2)}$ has two vertices.
theorem card_eq_two_of_mem_twoEdges {E : ι → Finset V} {s : Finset ι} {e : Finset V}
    (h : e ∈ twoEdges E s) : e.card = 2 := by
  obtain ⟨i, -, hi, rfl⟩ := mem_twoEdges.1 h
  exact hi

-- For a simple hypergraph, $H^{(2)} = \{e \in H : |e| = 2\}$.
theorem twoEdges_id {H : Finset (Finset V)} : twoEdges id H = H.filter fun e => e.card = 2 := by
  simp [twoEdges]

/-- $H^{(2)}$ is monotone in the index set. -/
private theorem twoEdges_mono {E : ι → Finset V} {s s' : Finset ι} (hs : s' ⊆ s) :
    twoEdges E s' ⊆ twoEdges E s :=
  Finset.image_subset_image (Finset.filter_subset_filter _ hs)

-- $v \in V(M)$ iff $v \in E_i$ for some $i \in M$.
@[simp] theorem mem_covered {E : ι → Finset V} {M : Finset ι} {v : V} :
    v ∈ covered E M ↔ ∃ i ∈ M, v ∈ E i := by
  simp [covered]

-- $u \in N_R(v)$ iff $\{u, v\} \in R$.
@[simp] theorem mem_nbr [Fintype V] {R : Finset (Finset V)} {u v : V} :
    u ∈ nbr R v ↔ {u, v} ∈ R := by
  simp [nbr]

-- $v \in V^{(x)}_+(G)$ iff $d_G(v) \ge x n$.
@[simp] theorem mem_highDeg [Fintype V] {G : Finset (Finset V)} {x : ℝ} {v : V} :
    v ∈ highDeg G x ↔ x * (Fintype.card V : ℝ) ≤ (degree G v : ℝ) := by
  simp [highDeg]

-- $v \in V^{(d)}(H)$ iff $d_H(v) = d$.
@[simp] theorem mem_degEq [Fintype V] {H : Finset (Finset V)} {d : ℕ} {v : V} :
    v ∈ degEq H d ↔ degree H v = d := by
  simp [degEq]

-- $f \in N_H(e)$ iff $f \in H$, $f \ne e$ and $f \cap e \ne \emptyset$.
@[simp] theorem mem_nbrs {H : Finset (Finset V)} {e f : Finset V} :
    f ∈ nbrs H e ↔ f ∈ H ∧ f ≠ e ∧ (f ∩ e).Nonempty := by
  simp [nbrs]

omit [DecidableEq V] in
-- $e \in \varphi^{-1}(i)$ iff $e \in H$ and $\varphi(e) = i$.
@[simp] theorem mem_colorClass {α : Type*} [DecidableEq α] {H : Finset (Finset V)}
    {c : Finset V → α} {i : α} {e : Finset V} : e ∈ colorClass H c i ↔ e ∈ H ∧ c e = i := by
  simp [colorClass]

omit [DecidableEq V] in
-- $H_{\mathrm{small}} \subseteq H$.
theorem smallEdges_subset {H : Finset (Finset V)} {r₁ : ℕ} : smallEdges H r₁ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
-- $H_{\mathrm{med}} \subseteq H$.
theorem mediumEdges_subset {H : Finset (Finset V)} {r₁ r₀ : ℕ} : mediumEdges H r₁ r₀ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
-- $H_{\mathrm{large}} \subseteq H$.
theorem largeEdges_subset {H : Finset (Finset V)} {r₀ : ℕ} : largeEdges H r₀ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
-- $H_{\mathrm{med}} \cup H_{\mathrm{large}} \subseteq H$.
theorem largerEdges_subset {H : Finset (Finset V)} {r₁ : ℕ} : largerEdges H r₁ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
-- $H_{\mathrm{ex}} \subseteq H$.
theorem extremalEdges_subset [Fintype V] {H : Finset (Finset V)} {δ : ℝ} :
    extremalEdges H δ ⊆ H :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
-- $H_{\mathrm{huge}} \subseteq H$.
theorem hugeEdges_subset [Fintype V] {H : Finset (Finset V)} {β : ℝ} : hugeEdges H β ⊆ H :=
  Finset.filter_subset _ _

/-- **Small, medium and large edges cover $H$** (Kang–Kelly–Kühn–Methuku–Osthus, Definition 2.3).
Let $H$ be a finite hypergraph on a type $V$ and $r_1, r_0 \in \mathbb{N}$. Then
$H_{\mathrm{small}} \cup H_{\mathrm{med}} \cup H_{\mathrm{large}} = H$, with no relation between
$r_1$ and $r_0$ assumed. The paper notes that the three sets partition $H$; disjointness is not part
of this statement.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (the remark after Definition 2.3)][kang2023efl]. -/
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

/-- **Normalised volume is at most one** (Kang–Kelly–Kühn–Methuku–Osthus, Section 3). Let $V$ be a
finite type with $n = |V|$ elements, let $H$ be a linear hypergraph on $V$ and let $W \subseteq H$.
Then $\mathrm{vol}(W) \le 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
theorem IsLinear.vol_le_one [Fintype V] {H W : Finset (Finset V)} (hH : IsLinear H)
    (hW : W ⊆ H) : vol W ≤ 1 := by
  unfold vol
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (Finset.sum_le_sum_of_subset hW).trans hH.sum_choose_two_le

/- **Perfect coverage implies nearly-perfect coverage** (Kang–Kelly–Kühn–Methuku–Osthus, Definition
2.1). Let $(E_i)_i$ be a family of finite subsets of a type $V$, let $(N_c)_{c \in C}$ be a family
of finite sets of indices, indexed by a finite type $C$, and let $U \subseteq V$ be finite. If
$(N_c)_{c \in C}$ has perfect coverage of $U$, then for every finite $S \subseteq V$ it has
nearly-perfect coverage of $U$ with defects in $S$. -/
theorem PerfectCoverage.nearlyPerfectCoverage {κ : Type*} [Fintype κ] {E : ι → Finset V}
    {N : κ → Finset ι} {U : Finset V} (h : PerfectCoverage E N U) (S : Finset V) :
    NearlyPerfectCoverage E N U S := by
  refine ⟨fun u hu => ?_, fun c => ?_⟩
  · rw [Finset.card_le_one]
    intro a ha
    exact absurd (h a hu) (Finset.mem_filter.1 ha).2
  · rw [Finset.sdiff_eq_empty_iff_subset.2 (h c)]
    exact ⟨by simp, Finset.empty_subset _⟩

-- Typicality with error $\gamma n$ implies typicality with any larger error.
theorem IsTypical.mono [Fintype V] {R G 𝒱 : Finset (Finset V)} {ρ γ γ' : ℝ}
    (h : IsTypical R G 𝒱 ρ γ) (hγ : γ ≤ γ') : IsTypical R G 𝒱 ρ γ' := by
  intro X hX v
  obtain ⟨h1, h2⟩ := h X hX v
  have : γ * (Fintype.card V : ℝ) ≤ γ' * Fintype.card V :=
    mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
  exact ⟨h1.trans this, h2.trans this⟩

/-- **Robustness of absorbers in $\gamma$** (Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.3). Let
$V$ be a finite type with $n = |V|$ elements, and let $H = (E_i)_{i \in s}$ be a multi-hypergraph on
$V$: a finite index set $s$ and a finite set $E_i \subseteq V$ for every index $i$. Let $\mathcal V$
be a finite family of finite subsets of $V$, $R$ a finite set of finite subsets of $V$, and
$\rho, \gamma, \gamma', \xi, \varepsilon$ reals with $\gamma \le \gamma'$. Every
$(\rho, \gamma, \xi, \varepsilon)$-absorber for $\mathcal V$ is a
$(\rho, \gamma', \xi, \varepsilon)$-absorber for $\mathcal V$. This is the first part of Observation
7.3, which the paper states for $\gamma < \gamma' < 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.3)][kang2023efl]. -/
theorem IsAbsorber.mono_gamma [Fintype V] {E : ι → Finset V} {s : Finset ι}
    {𝒱 R : Finset (Finset V)} {ρ γ γ' ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε)
    (hγ : γ ≤ γ') : IsAbsorber E s 𝒱 R ρ γ' ξ ε :=
  ⟨h.1, h.2.1.mono hγ, h.2.2⟩

omit [DecidableEq V] in
-- The index `inl e` of $H_{\mathrm{reg}}$ is the edge $e$.
@[simp] theorem regEdge_inl (e : Finset V) : regEdge (Sum.inl e : Finset V ⊕ (V × ℕ)) = e :=
  rfl

omit [DecidableEq V] in
-- The index `inr (w, k)` of $H_{\mathrm{reg}}$ is the singleton $\{w\}$.
@[simp] theorem regEdge_inr (p : V × ℕ) : regEdge (Sum.inr p : Finset V ⊕ (V × ℕ)) = {p.1} :=
  rfl

/-- **The regularised multi-hypergraph is linear** (Kang–Kelly–Kühn–Methuku–Osthus, Definition
10.5). Let $V$ be a finite type with $n = |V|$ elements, and let $H$ be a linear hypergraph on $V$.
Then $H_{\mathrm{reg}}$, the multi-hypergraph consisting of $H$ and $\max(0, n - 3 - d_H(w))$ copies
of the singleton edge $\{w\}$ at each $w \in V$, is linear.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Definition 10.5)][kang2023efl]. -/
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
