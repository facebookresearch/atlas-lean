/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The weighted double-cut-and-join distance and its complexity

Genomes are those of `WantedExt.Biology.ComputationalBiology.DCJDistanceWanted`: gene `i` of `N`
genes has the extremities `2i` (tail) and `2i + 1` (head), and a genome is a simple graph on the
extremities `Fin (2N)` in which each extremity lies in at most one adjacency (`IsGenome`). As in
Fertin, Jean and Tannier, a weighted genome `(G, w)` is a genome in which every extremity lies in
an adjacency, so a perfect matching (circular chromosomes, or co-tailed genomes with the
chromosome ends left out), with an intergene size `w e ∈ ℕ` on each adjacency `e`
(`IsWeightedGenome`); `w` is a function on all pairs of extremities that vanishes off the
adjacencies. Two weighted genomes are evenly weighted when their total sizes agree.

A wDCJ (`IsWDCJ`) is a double cut and join (`IsDCJ`) between weighted genomes that keeps the size
of every adjacency it does not cut and splits the total size of the two cut adjacencies between
the two new ones; `WDCJWithin g h k` says that at most `k` wDCJs transform `g` into `h`, and
`IsWDCJDistance g h d` that `d` is the least such `k`, the wDCJ distance.

The breakpoint graph of `g = (G, w₁)` and `h = (H, w₂)` is `G ⊔ H`; all its components are cycles
(`IsCycleComponent`), counted by `numCycles`. The imbalance of a cycle `C` is
`I(C) = w₁(C) - w₂(C)` (`imbalance`); `C` is balanced when `I(C) = 0`. With `c` cycles, `n_b`
balanced and `n_u` unbalanced ones, and `p` the largest number of parts of a partition of the
unbalanced cycles into parts of total imbalance `0` (`maxZeroSumParts`), the least number of
merges turning the unbalanced cycles into balanced ones is `m = n_u - p` (`minMerges`).

**Proposition 2, Theorems 7, 8, 11 and 12** (Fertin–Jean–Tannier 2017), as stated here. For
evenly weighted genomes on `N` genes:

1. if every cycle is balanced, the DCJ distance of the unweighted genomes, that is the `d` that
   the DCJ distance formula (`DCJDistanceWanted.dcj_distance`) provides, is the wDCJ distance,
   and it equals `N - n_b = N - c`; the statement takes the DCJ distance formula as a hypothesis;
2. `wDCJ(g₁, g₂) = N - c + 2m`;
3. deciding `wDCJ(g₁, g₂) ≤ K` is NP-complete, also with the intergene sizes and the bound in
   unary (strongly; the extremities stay in binary);
4. the distance is `4/3`-approximable in polynomial time;
5. the distance is fixed-parameter tractable in `n_u`, and computable in time polynomial in the
   input length and `3^{n_u}`, that is `2^{O(n_u)} · poly` (the source's bound is `O*(3^{n_u})`).

Complexity is stated with the repository's frameworks: decision problems over bitstrings with the
canonical bitstring encoding, as in `WantedExt.Complexity.NPComplete.DCJMedianWanted`;
NP-completeness `Cslib.Complexity.NPComplete` (membership in NP and NP-hardness, which
`DCJMedianWanted` writes out); polynomial time `IsPolyTime`; and fixed-parameter time `FPTTime`.
Strong NP-completeness is NP-completeness of the problem with its intergene sizes and bound in
unary. An `O*(3^{n_u})` bound counts operations of an algorithm on a random-access machine;
simulating it on the multi-stack Turing machines behind `IsPolyTime` keeps it polynomial in the
input length and `3^{n_u}`, but need not keep its base `3`. The fifth item is therefore stated as
polynomial time on the input padded with `3^{n_u}` entries, the padding convention of `FPTTime`
with `f k = 3^k`, together with fixed-parameter tractability (`FPTTime`), which it implies.

Lemma 1, Propositions 3 to 6 (on optimal scenarios), the hardness and approximability of
MAX-ZERO-SUM-TRIPLETS (Propositions 9 and 10), the integer linear programme and the
probabilistic model of the paper are not stated here.

Source: G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join
distance on both gene order and intergenic sizes", Algorithms Mol. Biol. 12 (2017), 16,
doi:10.1186/s13015-017-0107-y, Statement of the problem, Proposition 2, Theorems 7, 8, 11 and
12, and the discussion before Theorem 12.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
import all WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted
public import WantedExt.Complexity.NPComplete.DCJMedianWanted

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome IsDCJ)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent numCycles dcj_distance)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)
open MetaMathlibExt.ComplexityTheory (DecisionProblem IsPolyTime)
open MetaMathlibExt.Complexity.KeyTheorems.Parameterized (FPTTime)

variable {N : ℕ}

/-! ### Weighted genomes and wDCJs -/

/-- A graph on the extremities `Fin (2N)` of `N` genes (gene `i` has tail `2i` and head `2i + 1`)
together with a natural number for each pair of extremities. A weighted genome
(`IsWeightedGenome`) is such a pair `(G, w)` in which `G` is a perfect matching and `w` gives the
intergene sizes of its adjacencies. -/
abbrev WeightedGraph (N : ℕ) := SimpleGraph (Fin (2 * N)) × (Sym2 (Fin (2 * N)) → ℕ)

/-- `(G, w)` is a weighted genome: `G` is a genome (`IsGenome`: each extremity lies in at most one
adjacency) in which every extremity lies in an adjacency, so a perfect matching of the `2N`
extremities, and `w` vanishes on every pair of extremities that is not an adjacency of `G`. The
value `w e` on an adjacency `e` is its intergene size. -/
def IsWeightedGenome (g : WeightedGraph N) : Prop :=
  IsGenome g.1 ∧ (∀ v, ∃ u, g.1.Adj v u) ∧ ∀ e ∉ g.1.edgeSet, g.2 e = 0

/-- One wDCJ transforms the weighted genome `g = (G, w)` into the weighted genome `h = (H, w')`:
`g` and `h` are weighted genomes, `G` becomes `H` by one double cut and join (`IsDCJ`), every
adjacency of both `G` and `H` has the same size under `w'` as under `w`, and the total size is
unchanged, `∑ e, w' e = ∑ e, w e`.

Between perfect matchings a double cut and join cuts two adjacencies `ab` and `cd` and joins
`ac` and `bd` (or `ad` and `bc`), and the adjacencies of both `G` and `H` are those it does not
cut. So this is the wDCJ of Fertin, Jean and Tannier: the intergenes it does not cut keep their
sizes, and the two new intergenes get any sizes in `ℕ` adding up to `w(ab) + w(cd)`. -/
def IsWDCJ (g h : WeightedGraph N) : Prop :=
  IsWeightedGenome g ∧ IsWeightedGenome h ∧ IsDCJ g.1 h.1 ∧
    (∀ e ∈ g.1.edgeSet, e ∈ h.1.edgeSet → h.2 e = g.2 e) ∧ ∑ e, h.2 e = ∑ e, g.2 e

/-- At most `k` wDCJs transform `g` into `h`: there is a list of at most `k + 1` weighted graphs
that starts at `g`, ends at `h`, and in which each is obtained from the previous one by a wDCJ
(`IsWDCJ`). -/
def WDCJWithin (g h : WeightedGraph N) (k : ℕ) : Prop :=
  ∃ l : List (WeightedGraph N), l.length ≤ k + 1 ∧ l.head? = some g ∧ l.getLast? = some h ∧
    l.IsChain IsWDCJ

/-- `d` is the wDCJ distance `wDCJ(g, h)`: at most `d` wDCJs transform `g` into `h`
(`WDCJWithin`), and `d ≤ k` for every `k` such that at most `k` wDCJs transform `g` into `h`. -/
def IsWDCJDistance (g h : WeightedGraph N) (d : ℕ) : Prop :=
  WDCJWithin g h d ∧ ∀ k, WDCJWithin g h k → d ≤ k

/-! ### Balanced and unbalanced cycles of the breakpoint graph -/

open Classical in
/-- The imbalance `I(K) = w₁(K) - w₂(K)` of a component `K` of the breakpoint graph `G ⊔ H` of
`g = (G, w₁)` and `h = (H, w₂)`, an integer: `w₁(K)` and `w₂(K)` are the sums of `w₁ e` and of
`w₂ e` over the pairs `e` of extremities that both lie in `K`. For weighted genomes these are the
total intergene sizes of the adjacencies of `G` and of `H` in `K`. -/
noncomputable def imbalance (g h : WeightedGraph N) (K : (g.1 ⊔ h.1).ConnectedComponent) : ℤ :=
  ∑ e : Sym2 (Fin (2 * N)) with ∀ v ∈ e, (g.1 ⊔ h.1).connectedComponentMk v = K,
    ((g.2 e : ℤ) - h.2 e)

open Classical in
/-- The balanced cycles of the breakpoint graph of `g` and `h`: the components of `G ⊔ H` that
are cycles (`IsCycleComponent`) and have imbalance `0`. For weighted genomes every component of
`G ⊔ H` is a cycle. -/
noncomputable def balancedCycles (g h : WeightedGraph N) :
    Finset (g.1 ⊔ h.1).ConnectedComponent :=
  {K | IsCycleComponent g.1 h.1 K ∧ imbalance g h K = 0}

open Classical in
/-- The set `C_u` of unbalanced cycles of the breakpoint graph of `g` and `h`: the components of
`G ⊔ H` that are cycles (`IsCycleComponent`) and have nonzero imbalance. -/
noncomputable def unbalancedCycles (g h : WeightedGraph N) :
    Finset (g.1 ⊔ h.1).ConnectedComponent :=
  {K | IsCycleComponent g.1 h.1 K ∧ imbalance g h K ≠ 0}

open Classical in
/-- The largest number `p` of parts of a partition of the unbalanced cycles of `g` and `h` into
parts of total imbalance `0`, that is of a partition of the multiset of their imbalances into
the most zero-sum parts; `0` if there is no such partition. -/
noncomputable def maxZeroSumParts (g h : WeightedGraph N) : ℕ :=
  ({P : Finpartition (unbalancedCycles g h) | ∀ B ∈ P.parts, ∑ K ∈ B, imbalance g h K = 0} :
    Finset _).sup fun P => P.parts.card

open Classical in
theorem maxZeroSumParts_le_card (g h : WeightedGraph N) :
    maxZeroSumParts g h ≤ (unbalancedCycles g h).card := by
  unfold maxZeroSumParts
  exact Finset.sup_le fun P _ => P.card_parts_le_card

/-- The least number `m` of cycle merges that turn the unbalanced cycles of evenly weighted
genomes `g` and `h` into balanced cycles: `m = n_u - p`, where `n_u` is the number of unbalanced
cycles and `p = maxZeroSumParts g h` (`p ≤ n_u` by `maxZeroSumParts_le_card`). A merge joins two
cycles into one whose imbalance is the sum of theirs, so merges among the unbalanced cycles that
leave only balanced cycles merge the parts of a partition into zero-sum parts, a part of `k`
cycles taking `k - 1` merges and all of them `n_u` minus the number of parts. For weighted
genomes whose total sizes differ, no such merges exist: there is no zero-sum partition, `p = 0`
and the value is `n_u`. -/
noncomputable def minMerges (g h : WeightedGraph N) : ℕ :=
  (unbalancedCycles g h).card - maxZeroSumParts g h

/-! ### wDCJ-dist as a computational problem -/

/-- An input of wDCJ-dist, two weighted genomes on the same genes: the genes in unary (`n`
entries `true`), then the weighted adjacency lists of `g₁` and of `g₂` over the extremities
`0, …, 2n - 1` (gene `i` has tail `2i` and head `2i + 1`), each entry `((u, v), w)` an adjacency
`uv` of intergene size `w`. Under the canonical bitstring encoding its natural numbers are
written in binary. -/
abbrev WDCJInput := List Bool × List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)

/-- The weighted graph that a weighted adjacency list `l` describes on the extremities
`Fin (2n)` of the input `x`: the graph of the listed adjacencies
(`Cslib.Complexity.Karp.edgeGraph`), and on each pair of extremities the sum of the sizes listed
for it, in either orientation. A pair listed once gets its listed size, and a pair not listed
gets `0`. -/
def weightedGenome (x : WDCJInput) (l : List ((ℕ × ℕ) × ℕ)) : WeightedGraph x.1.length :=
  (Cslib.Complexity.Karp.edgeGraph (2 * x.1.length) (l.map Prod.fst),
    fun e => ((l.filter fun a => s(a.1.1, a.1.2) = e.map Fin.val).map Prod.snd).sum)

/-- The first weighted graph `g₁` of an input: the one its first list describes. -/
def firstGenome (x : WDCJInput) : WeightedGraph x.1.length := weightedGenome x x.2.1

/-- The second weighted graph `g₂` of an input: the one its second list describes. -/
def secondGenome (x : WDCJInput) : WeightedGraph x.1.length := weightedGenome x x.2.2

/-- A weighted adjacency list describes a weighted genome on the extremities of `x`: no adjacency
is listed twice, in either orientation; both extremities of each listed adjacency are below `2n`
and distinct; and the weighted graph it describes is a weighted genome (`IsWeightedGenome`), so
every extremity lies in exactly one listed adjacency. -/
def WeightedGenomeList (x : WDCJInput) (l : List ((ℕ × ℕ) × ℕ)) : Prop :=
  (l.map Prod.fst).Nodup ∧
    (∀ a ∈ l, a.1.1 < 2 * x.1.length ∧ a.1.2 < 2 * x.1.length ∧ a.1.1 ≠ a.1.2 ∧
      (a.1.2, a.1.1) ∉ l.map Prod.fst) ∧
    IsWeightedGenome (weightedGenome x l)

/-- A well-formed input: the gene list is a unary number (all entries `true`), both lists
describe weighted genomes (`WeightedGenomeList`), and the two weighted genomes are evenly
weighted, with equal total intergene sizes. -/
def WellFormed (x : WDCJInput) : Prop :=
  (∀ b ∈ x.1, b = true) ∧ WeightedGenomeList x x.2.1 ∧ WeightedGenomeList x x.2.2 ∧
    ∑ e, (firstGenome x).2 e = ∑ e, (secondGenome x).2 e

/-- An instance of the decision version of wDCJ-dist: an input and a bound `K`, written in binary
under the canonical bitstring encoding. -/
abbrev WDCJInstance := WDCJInput × ℕ

/-- An instance `(x, K)` is feasible when at most `K` wDCJs transform the first weighted genome of
`x` into the second, so that `wDCJ(g₁, g₂) ≤ K`. -/
def WDCJFeasible (i : WDCJInstance) : Prop :=
  WDCJWithin (firstGenome i.1) (secondGenome i.1) i.2

open Classical in
/-- wDCJ-dist as a decision problem over bitstrings, its numbers in binary: a bitstring is
accepted exactly when it decodes, under the canonical bitstring encoding, to an instance `(x, K)`
whose input `x` is well formed (`WellFormed`) and such that at most `K` wDCJs transform the first
weighted genome of `x` into the second. Every other bitstring is rejected. -/
noncomputable def wdcjDec : DecisionProblem := fun s =>
  match bitDecode (α := WDCJInstance) s with
  | some i => decide (WellFormed i.1 ∧ WDCJFeasible i)
  | none => false

/-- An instance of wDCJ-dist with its numbers in unary: as `WDCJInstance`, with each intergene
size and the bound replaced by a list of booleans, which stands for its length when all its
entries are `true` (`IsUnary`). The extremities stay in binary: they are below `2n`, and the `n`
genes are in unary. -/
abbrev WDCJUnaryInstance :=
  (List Bool × List ((ℕ × ℕ) × List Bool) × List ((ℕ × ℕ) × List Bool)) × List Bool

/-- Every number of a unary instance is in unary: each list standing for an intergene size, and
the list standing for the bound, has all its entries `true`. -/
def IsUnary (u : WDCJUnaryInstance) : Prop :=
  (∀ a ∈ u.1.2.1, ∀ b ∈ a.2, b = true) ∧ (∀ a ∈ u.1.2.2, ∀ b ∈ a.2, b = true) ∧
    ∀ b ∈ u.2, b = true

/-- The instance with binary numbers that a unary instance stands for: each list standing for an
intergene size or for the bound is replaced by its length. -/
def ofUnary (u : WDCJUnaryInstance) : WDCJInstance :=
  ((u.1.1, u.1.2.1.map fun a => (a.1, a.2.length), u.1.2.2.map fun a => (a.1, a.2.length)),
    u.2.length)

open Classical in
/-- wDCJ-dist as a decision problem over bitstrings, its intergene sizes and bound in unary: a
bitstring is accepted exactly when it decodes, under the canonical bitstring encoding, to a unary
instance `u` whose numbers are in unary (`IsUnary`) and whose binary form `ofUnary u = (x, K)`
has a well-formed input `x` such that at most `K` wDCJs transform the first weighted genome of
`x` into the second. Every other bitstring is rejected. -/
noncomputable def wdcjUnaryDec : DecisionProblem := fun s =>
  match bitDecode (α := WDCJUnaryInstance) s with
  | some u => decide (IsUnary u ∧ WellFormed (ofUnary u).1 ∧ WDCJFeasible (ofUnary u))
  | none => false

/-! ### The theorem -/

/-- **The wDCJ distance formula and its complexity** (Fertin, Jean and Tannier 2017). Let
`g = (G, w₁)` and `h = (H, w₂)` be weighted genomes on the extremities of `N` genes
(`IsWeightedGenome`: perfect matchings with intergene sizes) that are evenly weighted,
`∑ e, w₁ e = ∑ e, w₂ e`. Write `c` for the number of cycles of their breakpoint graph `G ⊔ H`
(`numCycles`), `n_b` for the number of balanced ones (`balancedCycles`), `n_u` for the number of
unbalanced ones (`unbalancedCycles`), and `m` for `minMerges g h = n_u - p`, where `p` is the
largest number of parts of a partition of the unbalanced cycles into parts of total imbalance `0`
(`maxZeroSumParts`). A natural number `d` is the wDCJ distance when at most `d` wDCJs transform
`g` into `h` and no fewer do (`IsWDCJDistance`).

The statement takes the DCJ distance formula (`DCJDistanceWanted.dcj_distance`) as a hypothesis.
For genomes `A` and `B` on the same genes it provides a `d` with `2d = 2N - 2C - I` (`C` cycles
and `I` odd paths in the adjacency graph) such that at most `d` DCJs transform `A` into `B` and
no fewer do: the DCJ distance. Write `d_DCJ(G, H)` for the `d` it provides for `G` and `H`. Then:

1. if every cycle of `G ⊔ H` has imbalance `0`, then `d_DCJ(G, H)` is the wDCJ distance, and
   `d_DCJ(G, H) = N - c` and `d_DCJ(G, H) = N - n_b`;
2. there is `d` with `d = N - c + 2m` that is the wDCJ distance.

For the computational problem, inputs are pairs of weighted adjacency lists (`WDCJInput`), whose
weighted genomes are `firstGenome x` and `secondGenome x`, and `WellFormed x` says that both
lists describe weighted genomes and that these are evenly weighted. Then:

3. the decision problem that accepts the encodings of the instances `(x, K)` such that `x` is
   well formed and at most `K` wDCJs transform its first weighted genome into its second is
   NP-complete (`Cslib.Complexity.NPComplete`: in NP and NP-hard under polynomial-time many-one
   reductions), both with its numbers in binary (`wdcjDec`) and with its intergene sizes and `K`
   in unary (`wdcjUnaryDec`), so it is strongly NP-complete;
4. there is a polynomial-time computable `A` (`IsPolyTime`) such that for every well-formed input
   `x`, at most `A x` wDCJs transform the first weighted genome of `x` into the second, and
   `3 · A x ≤ 4k` for every `k` such that at most `k` wDCJs do: `A` approximates the wDCJ
   distance within a factor `4/3`;
5. the wDCJ distance is computed in fixed-parameter time in `n_u`: there is `R` computable in FPT
   time (`FPTTime`) such that, for every well-formed input `x`, `R` applied to the encoding of
   `x` and to the number `n_u` of unbalanced cycles of its weighted genomes is their wDCJ
   distance; and there is a polynomial-time computable `A` such that, for every well-formed input
   `x`, `A` applied to the encoding of `x` and to the list of `3^{n_u}` entries `true` is their
   wDCJ distance. The first part follows from the second, with `f k = 3^k`. The distance is thus
   computed in time polynomial in the input length and in `3^{n_u}`, that is in time
   `2^{O(n_u)} · poly(|x|)`: the base `3` of the source's bound `O*(3^{n_u})`, which counts the
   operations of a random-access machine, is not kept.

Source: G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join
distance on both gene order and intergenic sizes", Algorithms Mol. Biol. 12 (2017), 16,
doi:10.1186/s13015-017-0107-y, Statement of the problem (`DCJ(g₁, g₂) = n - c`), Proposition 2,
Theorems 7, 8, 11 and 12, and the discussion before Theorem 12 (`m = n_u - p`). -/
theorem_wanted wdcj_distance :
    (∀ {N : ℕ} (g h : WeightedGraph N) (hg : IsWeightedGenome g) (hh : IsWeightedGenome h),
        ∑ e, g.2 e = ∑ e, h.2 e →
      ((∀ K, IsCycleComponent g.1 h.1 K → imbalance g h K = 0) →
          IsWDCJDistance g h (❰dcj_distance❱ g.1 h.1 hg.1 hh.1).choose ∧
            ((❰dcj_distance❱ g.1 h.1 hg.1 hh.1).choose : ℤ) = N - numCycles g.1 h.1 ∧
            ((❰dcj_distance❱ g.1 h.1 hg.1 hh.1).choose : ℤ) = N - (balancedCycles g h).card) ∧
        ∃ d : ℕ, (d : ℤ) = N - numCycles g.1 h.1 + 2 * minMerges g h ∧ IsWDCJDistance g h d) ∧
    (Cslib.Complexity.NPComplete wdcjDec ∧ Cslib.Complexity.NPComplete wdcjUnaryDec) ∧
    (∃ A : WDCJInput → ℕ, IsPolyTime A ∧ ∀ x, WellFormed x →
      WDCJWithin (firstGenome x) (secondGenome x) (A x) ∧
        ∀ k, WDCJWithin (firstGenome x) (secondGenome x) k → 3 * A x ≤ 4 * k) ∧
    (∃ R : List Bool × ℕ → ℕ, FPTTime R ∧ ∀ x, WellFormed x →
      IsWDCJDistance (firstGenome x) (secondGenome x)
        (R (bitEncode x, (unbalancedCycles (firstGenome x) (secondGenome x)).card))) ∧
    ∃ A : List Bool × List Bool → ℕ, IsPolyTime A ∧ ∀ x, WellFormed x →
      IsWDCJDistance (firstGenome x) (secondGenome x) (A (bitEncode x,
        List.replicate (3 ^ (unbalancedCycles (firstGenome x) (secondGenome x)).card) true))

end WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted
