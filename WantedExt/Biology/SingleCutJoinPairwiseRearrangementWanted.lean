/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pairwise Rearrangement is FPT in the Single Cut-and-Join model

Genomes on the same `N` genes are those of
`WantedExt.Complexity.NPComplete.DCJMedianWanted`: gene `g` has the extremities `2g` (tail)
and `2g + 1` (head), and a genome is a simple graph on the extremities `Fin (2N)` in which
each extremity lies in at most one adjacency (`IsGenome`); an extremity in none is a telomere.
Chromosomes may be any mix of linear and circular ones.

In the Single Cut-and-Join (SCaJ) model the allowed operations (`IsSCaJ`) are, for extremities
`a`, `b` and `c`: _cut_, an adjacency `ab` becomes the telomeres `a` and `b`; _join_, two
telomeres `a` and `b` become an adjacency `ab`; and _cut-join_, an adjacency `ab` and a
telomere `c` become the adjacency `ac` and the telomere `b`. Double-cut-join, the fourth
disjunct of `IsDCJ`, is not allowed. A _scenario_ (`SCaJWithin`) is a sequence of operations
turning one genome into another; the _distance_ (`IsSCaJDistance`) is the minimum length, and
a scenario of that length is _most parsimonious_. _Pairwise Rearrangement_ asks for the number
of most parsimonious scenarios (`numScenarios`).

The _adjacency graph_ of two genomes has the adjacencies and telomeres of both genomes as
vertices, joined when they share an extremity; its components are cycles and paths. As in
`WantedExt.Biology.ComputationalBiology.DCJDistanceWanted`, they correspond to the connected
components of the union graph `A ⊔ B` on the extremities: a component is a cycle exactly when
every extremity in it lies in an adjacency of both genomes (`IsCycleComponent`), and its
number of edges is its number of extremities. A component is _trivial_ if it is a cycle of
length `2` (an adjacency shared by both genomes) or a path of length `1` (a shared telomere);
every other component is _nontrivial_ (`IsNontrivialComponent`), counted by
`nontrivialComponents`.

**Theorem 1.1 and Corollary 1.2** (Bailey et al. 2024). In the SCaJ model, Pairwise
Rearrangement (counting most parsimonious scenarios) is fixed-parameter tractable in the
number of nontrivial components of the adjacency graph. Since every nontrivial component
contributes at least one to the distance, it is also fixed-parameter tractable in the
distance `d(G₁, G₂)`.

Fixed-parameter tractability is stated with the repository's `FPTTime`: the count is computed
by a function `R` of the encoded input and the parameter that agrees with a polynomial-time
function on the input padded with the parameter. Scenarios are counted as sequences of
operation data (`SCaJStep`): cuts and joins are stored with `p < q`, so each unordered
operation has exactly one representative, and the parameters of a cut-join are determined by
the two genomes it joins; the valid step sequences of length `d` are exactly the scenarios of
length `d`. The existence of the distance is asserted as part of the statement. The crowns,
`W`-, `M`- and `N`-shaped paths, the obstructions and the recurrences of the proof are not
stated here.

Source: L. Bailey, H. S. Blake, G. Cochran, N. Fox, M. Levet, R. Mahmoud, I. Singgih,
G. Stadnyk and A. Wiedemann, "Pairwise Rearrangement is Fixed-Parameter Tractable in the
Single Cut-and-Join Model", arXiv:2402.01942 (2024), Theorem 1.1, Corollary 1.2, Section 2
(operations and adjacency graph), Proposition 3.2, Theorem 3.3 and Propositions 3.5-3.6,
doi:10.48550/arXiv.2402.01942.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted
public import WantedExt.Complexity.NPComplete.DCJMedianWanted

@[expose] public section

namespace WantedExt.Biology.SingleCutJoinPairwiseRearrangementWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted (IsCycleComponent)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.KeyTheorems.Parameterized (FPTTime)

/-- One single cut-and-join transforms the genome `G` into `H`: cutting an adjacency `pq`
into the telomeres `p` and `q`; joining two telomeres `p ≠ q` into an adjacency `pq`; or the
cut-join replacing an adjacency `pq` and a telomere `r` by the adjacency `pr` (making `q` a
telomere). These are the first three disjuncts of `IsDCJ`; double-cut-join is not allowed. -/
def IsSCaJ {V : Type} (G H : SimpleGraph V) : Prop :=
  (∃ p q, G.Adj p q ∧ H = G.deleteEdges {s(p, q)}) ∨
  (∃ p q, p ≠ q ∧ (∀ x, ¬ G.Adj p x) ∧ (∀ x, ¬ G.Adj q x) ∧ H = G ⊔ SimpleGraph.edge p q) ∨
  (∃ p q r, G.Adj p q ∧ (∀ x, ¬ G.Adj r x) ∧
    H = G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r)

/-- At most `k` single cut-and-joins transform `G` into `H`: a scenario of length at most `k`,
a sequence of at most `k + 1` genomes from `G` to `H` in which each is obtained from the
previous one by a single cut-and-join (`IsSCaJ`). -/
def SCaJWithin {V : Type} (G H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ l : List (SimpleGraph V), l.length ≤ k + 1 ∧ l.head? = some G ∧ l.getLast? = some H ∧
    l.IsChain IsSCaJ

/-- `d` is the SCaJ distance of `G` and `H`: at most `d` single cut-and-joins transform `G`
into `H` (`SCaJWithin`), and `d ≤ k` for every `k` such that at most `k` do. -/
def IsSCaJDistance {N : ℕ} (G H : SimpleGraph (Fin (2 * N))) (d : ℕ) : Prop :=
  SCaJWithin G H d ∧ ∀ k, SCaJWithin G H k → d ≤ k

/-- One single cut-and-join operation, as data: a cut of an adjacency `pq`, a join of two
telomeres `p` and `q`, or a cut-join of an adjacency `pq` with a telomere `r`, producing the
adjacency `pr` and the telomere `q`. -/
inductive SCaJStep (N : ℕ) where
  | cut (p q : Fin (2 * N)) : SCaJStep N
  | join (p q : Fin (2 * N)) : SCaJStep N
  | cutJoin (p q r : Fin (2 * N)) : SCaJStep N
deriving DecidableEq

/-- `SCaJStep N` as nested sums, for the `Fintype` instance. -/
def SCaJStep.equivSum (N : ℕ) :
    SCaJStep N ≃ (Fin (2 * N) × Fin (2 * N)) ⊕ (Fin (2 * N) × Fin (2 * N)) ⊕
      (Fin (2 * N) × Fin (2 * N) × Fin (2 * N)) where
  toFun
    | .cut p q => .inl (p, q)
    | .join p q => .inr (.inl (p, q))
    | .cutJoin p q r => .inr (.inr (p, q, r))
  invFun
    | .inl (p, q) => .cut p q
    | .inr (.inl (p, q)) => .join p q
    | .inr (.inr (p, q, r)) => .cutJoin p q r
  left_inv s := by cases s <;> rfl
  right_inv s := by
    cases s with
    | inl p => obtain ⟨p, q⟩ := p; rfl
    | inr s =>
      cases s with
      | inl p => obtain ⟨p, q⟩ := p; rfl
      | inr p => obtain ⟨p, q, r⟩ := p; rfl

/-- Finitely many single cut-and-join operations on `N` genes. -/
instance SCaJStep.fintype (N : ℕ) : Fintype (SCaJStep N) :=
  Fintype.ofEquiv _ (SCaJStep.equivSum N).symm

open Classical in
/-- Applying one single cut-and-join step to a genome: the resulting genome when the step is
legal, and `none` otherwise. Cuts and joins are legal only with `p < q`, so each unordered
operation has exactly one representative; the parameters of a legal cut-join are determined by
the two genomes it joins. -/
noncomputable def applyStep {N : ℕ} (G : SimpleGraph (Fin (2 * N))) :
    SCaJStep N → Option (SimpleGraph (Fin (2 * N)))
  | .cut p q => if p < q ∧ G.Adj p q then some (G.deleteEdges {s(p, q)}) else none
  | .join p q =>
      if p < q ∧ (∀ x, ¬ G.Adj p x) ∧ (∀ x, ¬ G.Adj q x) then
        some (G ⊔ SimpleGraph.edge p q)
      else none
  | .cutJoin p q r =>
      if G.Adj p q ∧ (∀ x, ¬ G.Adj r x) then
        some (G.deleteEdges {s(p, q)} ⊔ SimpleGraph.edge p r)
      else none

/-- Running a scenario, a sequence of `d` steps, from `G`: the genome reached when every step
is legal, and `none` otherwise. -/
noncomputable def runSteps {N d : ℕ} (G : SimpleGraph (Fin (2 * N)))
    (s : Fin d → SCaJStep N) : Option (SimpleGraph (Fin (2 * N))) :=
  (List.ofFn fun i => s i).foldl (fun acc st => acc.bind fun G' => applyStep G' st) (some G)

open Classical in
/-- The number of scenarios of length exactly `d` from `G` to `H`: the valid step sequences,
of which there are finitely many. At the SCaJ distance these are the most parsimonious
scenarios. -/
noncomputable def numScenarios {N : ℕ} (G H : SimpleGraph (Fin (2 * N))) (d : ℕ) : ℕ :=
  Fintype.card { s : Fin d → SCaJStep N // runSteps G s = some H }

/-- A component `K` of `A ⊔ B` is nontrivial: it is neither a cycle on two extremities (a
cycle of length `2` of the adjacency graph, an adjacency shared by both genomes) nor a
non-cycle on one extremity (a path of length `1`, a shared telomere). -/
def IsNontrivialComponent {N : ℕ} (A B : SimpleGraph (Fin (2 * N)))
    (K : (A ⊔ B).ConnectedComponent) : Prop :=
  ¬ (IsCycleComponent A B K ∧ Nat.card {v // (A ⊔ B).connectedComponentMk v = K} = 2) ∧
  ¬ (¬ IsCycleComponent A B K ∧ Nat.card {v // (A ⊔ B).connectedComponentMk v = K} = 1)

open Classical in
/-- The nontrivial components of the adjacency graph of `A` and `B`, as components of
`A ⊔ B`. -/
noncomputable def nontrivialComponents {N : ℕ} (A B : SimpleGraph (Fin (2 * N))) :
    Finset (A ⊔ B).ConnectedComponent :=
  {K | IsNontrivialComponent A B K}

/-- An input of Pairwise Rearrangement, two genomes on the same genes: the genes in unary (`n`
entries `true`), then the adjacency lists of `G₁` and of `G₂` over the extremities `0, …,
2n - 1` (gene `g` has tail `2g` and head `2g + 1`). -/
abbrev SCaJInput := List Bool × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The graph of an adjacency list on the extremities `Fin (2n)`: two distinct extremities
are adjacent when the pair, in either order, is listed (`Cslib.Complexity.Karp.edgeGraph`). -/
def inputGenome (x : SCaJInput) (adj : List (ℕ × ℕ)) : SimpleGraph (Fin (2 * x.1.length)) :=
  Cslib.Complexity.Karp.edgeGraph (2 * x.1.length) adj

/-- The first genome of an input: the one its first list describes. -/
def firstGenome (x : SCaJInput) : SimpleGraph (Fin (2 * x.1.length)) := inputGenome x x.2.1

/-- The second genome of an input: the one its second list describes. -/
def secondGenome (x : SCaJInput) : SimpleGraph (Fin (2 * x.1.length)) := inputGenome x x.2.2

/-- An adjacency list describes a genome on the extremities `0, …, 2n - 1`: no adjacency is
listed twice in either orientation, both extremities of each are below `2n` and distinct, and
each extremity lies in at most one adjacency (`IsGenome` of the graph it builds). -/
def GenomeList (x : SCaJInput) (adj : List (ℕ × ℕ)) : Prop :=
  adj.Nodup ∧ (∀ e ∈ adj, e.1 < 2 * x.1.length ∧ e.2 < 2 * x.1.length ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ adj) ∧ IsGenome (inputGenome x adj)

/-- A well-formed input: the gene list is a unary number (all entries `true`), and each of
the two adjacency lists describes a genome. -/
def WellFormed (x : SCaJInput) : Prop :=
  (∀ b ∈ x.1, b = true) ∧ GenomeList x x.2.1 ∧ GenomeList x x.2.2

/-- **Pairwise Rearrangement in the Single Cut-and-Join model is fixed-parameter tractable.**
For genomes `G₁` and `G₂` on the same genes, write `d(G₁, G₂)` for their SCaJ distance (the
least `d` with `IsSCaJDistance G₁ G₂ d`) and `k` for the number of nontrivial components of
their adjacency graph (`nontrivialComponents`: neither cycles of length `2` nor paths of
length `1`). The number of most parsimonious SCaJ scenarios (`numScenarios` at the distance)
is computed in fixed-parameter time (`FPTTime`) in `k`, and also in fixed-parameter time in
`d(G₁, G₂)`.

Source: L. Bailey et al., "Pairwise Rearrangement is Fixed-Parameter Tractable in the Single
Cut-and-Join Model", arXiv:2402.01942 (2024), Theorem 1.1 and Corollary 1.2. -/
theorem_wanted scaj_pairwise_rearrangement_fpt :
    (∃ R : List Bool × ℕ → ℕ, FPTTime R ∧ ∀ x, WellFormed x →
      ∃ d, IsSCaJDistance (firstGenome x) (secondGenome x) d ∧
        R (bitEncode x, (nontrivialComponents (firstGenome x) (secondGenome x)).card) =
          numScenarios (firstGenome x) (secondGenome x) d) ∧
    ∃ R : List Bool × ℕ → ℕ, FPTTime R ∧ ∀ x, WellFormed x →
      ∃ d, IsSCaJDistance (firstGenome x) (secondGenome x) d ∧
        R (bitEncode x, d) = numScenarios (firstGenome x) (secondGenome x) d

end WantedExt.Biology.SingleCutJoinPairwiseRearrangementWanted
