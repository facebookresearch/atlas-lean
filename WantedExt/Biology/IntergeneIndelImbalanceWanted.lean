/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sorting by wDCJs and indels in intergenes: the minimum indel cost is the imbalance

Weighted genomes and wDCJs are those of
`WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted`: gene `i` of `N` genes has the
extremities `2i` and `2i + 1`, a weighted genome `(G, w)` is a perfect matching `G` of the
extremities `Fin (2N)` (its edges are the adjacencies) with an intergene size `w e ∈ ℕ` on each
adjacency `e` (`IsWeightedGenome`), and a wDCJ (`IsWDCJ`) replaces two adjacencies `ab`, `cd` by
`ac`, `bd` (or `ad`, `bc`), keeping the other sizes and the total size. An indel of size `δ > 0`
(`IsIndel`) changes the size of one adjacency by `δ`, up or down.

The breakpoint graph of `g₁ = (G₁, w₁)` and `g₂ = (G₂, w₂)` is `G₁ ⊔ G₂`; its components are
cycles, counted by `numCycles` (`DCJDistanceWanted`). The imbalance of a cycle `C` is
`I(C) = w₁(C) - w₂(C)` (`WeightedDCJDistanceWanted.imbalance`) and the imbalance of the breakpoint
graph is `I(BG(g₁, g₂)) = ∑_C |I(C)|` (`bgImbalance`). A wDCJ on `g₁` is valid when it increases
the number of cycles of the breakpoint graph with `g₂` by one (`IsValidWDCJ`).

A wDCJ scenario with indels from `g₁` to `g₂` is a sequence of weighted genomes from `g₁` to `g₂`
in which each step is a wDCJ or an indel (`IsScenario`); it is valid when each of its wDCJs is
valid (`IsValidScenario`), and its cost is the total size of its indels (`indelCost`). The pair
`(e, f)` of edges of `g₁` in one cycle `C` is bounded (`IsBoundedPair`, Definition 1) when, with
`W = w₁(e) + w₁(f)` and `P` either of the two paths of `C` with `e` and `f` removed,
`I(C) ≥ 0 → I(P) ≥ -W` and `I(C) ≤ 0 → I(P) ≤ 0` (`pathImbalance`). For edges of `g₂` the
definition is the same with `-I` for `I`, that is with the roles of `g₁` and `g₂` exchanged.

Algorithm 1 of the source acts on both genomes until they coincide. While the breakpoint graph
has a non-trivial cycle, it takes an edge `e_m` of minimum size in such a cycle and performs a
valid steady wDCJ on the two edges neighbouring `e_m` (they belong to the other genome); once all
cycles are trivial, it balances each unbalanced trivial cycle by an indel on its edge of `g₁`
(`AlgStep`, `IsAlgRun`). The operations it performs are recorded compactly, seven numbers per
operation (`OpCode`); the scenario from `g₁` to `g₂` they yield (`forwardScenario`) applies the
operations on `g₁` in order and then the inverses of those on `g₂` in reverse order. Running
times are counted on the repository's unit-cost random-access machine
(`Cslib.Decidability.ramExecN`, one step per instruction).

Sources: L. Bulteau, G. Fertin and E. Tannier, "Genome rearrangements with indels in intergenes
restrict the scenario space", BMC Bioinformatics 17 (Suppl 14) (2016), 426,
doi:10.1186/s12859-016-1264-6, Statement of the problem, Definition 1, Lemmas 1 and 2,
Corollary 1, Algorithm 1 and Theorem 1; DCJ distance of A. Bergeron, J. Mixtacki and J. Stoye,
WABI 2006.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.List.Destutter
public import WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
import all WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
public import WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted

@[expose] public section

namespace WantedExt.Biology.IntergeneIndelImbalanceWanted

open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent numCycles dcj_distance)
open WantedExt.Biology.ComputationalBiology.WeightedDCJDistanceWanted
  (WeightedGraph IsWeightedGenome IsWDCJ imbalance WDCJInput firstGenome secondGenome
    WeightedGenomeList)
open Cslib.Decidability (RAMInstr RAMState ramInit ramExecN)

variable {N : ℕ}

/-! ### Indels, valid wDCJs and scenarios -/

/-- One indel transforms the weighted genome `g = (G, w)` into the weighted genome
`g' = (G, w')`: the adjacencies are unchanged and the size of exactly one adjacency `e` of `G`
changes, by `δ = |w'(e) - w(e)| > 0`; all other sizes are unchanged. -/
def IsIndel (g g' : WeightedGraph N) : Prop :=
  IsWeightedGenome g ∧ IsWeightedGenome g' ∧ g'.1 = g.1 ∧
    ∃ e ∈ g.1.edgeSet, g'.2 e ≠ g.2 e ∧ ∀ e', e' ≠ e → g'.2 e' = g.2 e'

/-- The size `δ` of an indel from `g` to `g'`: the total change `∑ e, |w'(e) - w(e)|` of the
sizes, which for an indel is the change of the one size it modifies. -/
def indelSize (g g' : WeightedGraph N) : ℕ :=
  ∑ e, ((g'.2 e : ℤ) - g.2 e).natAbs

open Classical in
/-- The imbalance `I(BG(g, h)) = ∑_C |I(C)|` of the breakpoint graph `G ⊔ H` of `g = (G, w₁)` and
`h = (H, w₂)`, the sum over its cycles `C` of the absolute imbalance `|w₁(C) - w₂(C)|`. -/
noncomputable def bgImbalance (g h : WeightedGraph N) : ℕ :=
  ∑ K : (g.1 ⊔ h.1).ConnectedComponent with IsCycleComponent g.1 h.1 K, (imbalance g h K).natAbs

/-- A valid wDCJ on `g` towards the target `h`: a wDCJ from `g` to `g'` (`IsWDCJ`) that increases
the number of cycles of the breakpoint graph with `h` by one. -/
def IsValidWDCJ (h g g' : WeightedGraph N) : Prop :=
  IsWDCJ g g' ∧ numCycles g'.1 h.1 = numCycles g.1 h.1 + 1

/-- The wDCJ from `g` to `g'` acts on the two distinct adjacencies `e` and `f` of `g`: it cuts
both, so that neither is an adjacency of `g'`. -/
def ActsOn (g g' : WeightedGraph N) (e f : Sym2 (Fin (2 * N))) : Prop :=
  e ≠ f ∧ e ∈ g.1.edgeSet ∧ f ∈ g.1.edgeSet ∧ e ∉ g'.1.edgeSet ∧ f ∉ g'.1.edgeSet

/-- `l` is a wDCJ scenario with indels from `g` to `h`: a list of weighted graphs starting at `g`
and ending at `h` in which each is obtained from the previous one by a wDCJ (`IsWDCJ`) or by an
indel (`IsIndel`). -/
def IsScenario (g h : WeightedGraph N) (l : List (WeightedGraph N)) : Prop :=
  l.head? = some g ∧ l.getLast? = some h ∧ l.IsChain fun a b => IsWDCJ a b ∨ IsIndel a b

/-- A scenario `l` towards `h` is valid when each of its wDCJ steps is valid towards `h`
(`IsValidWDCJ`): it increases the number of cycles of the breakpoint graph with `h` by one. -/
def IsValidScenario (h : WeightedGraph N) (l : List (WeightedGraph N)) : Prop :=
  ∀ p ∈ l.zip l.tail, IsWDCJ p.1 p.2 → IsValidWDCJ h p.1 p.2

open Classical in
/-- The number of wDCJ steps of a scenario `l`. -/
noncomputable def numWDCJ (l : List (WeightedGraph N)) : ℕ :=
  (l.zip l.tail).countP fun p => decide (IsWDCJ p.1 p.2)

open Classical in
/-- The cost `c(g₁, g₂)` of a scenario `l`: the sum of the sizes of its indels. -/
noncomputable def indelCost (l : List (WeightedGraph N)) : ℕ :=
  ((l.zip l.tail).map fun p => if IsIndel p.1 p.2 then indelSize p.1 p.2 else 0).sum

/-! ### Bounded pairs -/

open Classical in
/-- The imbalance `I(P) = w₁(P) - w₂(P)` of the path `P` through the extremity `v` that remains of
its cycle of `G ⊔ H` once the adjacencies `e` and `f` of `g = (G, w₁)` are removed: the sum of
`w₁ e' - w₂ e'` over the pairs `e'` of extremities that both lie in the component of `v` in
`(G \ {e, f}) ⊔ H`. -/
noncomputable def pathImbalance (g h : WeightedGraph N) (e f : Sym2 (Fin (2 * N)))
    (v : Fin (2 * N)) : ℤ :=
  ∑ e' : Sym2 (Fin (2 * N)) with ∀ x ∈ e',
      (g.1.deleteEdges {e, f} ⊔ h.1).connectedComponentMk x =
        (g.1.deleteEdges {e, f} ⊔ h.1).connectedComponentMk v,
    ((g.2 e' : ℤ) - h.2 e')

/-- **Bounded pair** (Definition 1). Two distinct adjacencies `e` and `f` of `g = (G, w₁)` that
lie in one cycle `C` of the breakpoint graph `G ⊔ H` form a bounded pair when, with
`W = w₁(e) + w₁(f)`, each of the two paths `P` of `C` with `e` and `f` removed (the paths through
the two extremities of `e`) satisfies `I(P) ≥ -W` if `I(C) ≥ 0`, and `I(P) ≤ 0` if `I(C) ≤ 0`.
For two adjacencies of `h` the bounded pairs are those of `IsBoundedPair h g`. -/
def IsBoundedPair (g h : WeightedGraph N) (e f : Sym2 (Fin (2 * N))) : Prop :=
  e ≠ f ∧ e ∈ g.1.edgeSet ∧ f ∈ g.1.edgeSet ∧
    ∀ u ∈ e, (∀ v ∈ f, (g.1 ⊔ h.1).Reachable u v) ∧
      (0 ≤ imbalance g h ((g.1 ⊔ h.1).connectedComponentMk u) →
        -((g.2 e : ℤ) + g.2 f) ≤ pathImbalance g h e f u) ∧
      (imbalance g h ((g.1 ⊔ h.1).connectedComponentMk u) ≤ 0 → pathImbalance g h e f u ≤ 0)

/-- `xy` is an edge `e_m` of minimum size in a non-trivial cycle of the breakpoint graph of `g`
and `h`, taken from `h`: `xy` is an adjacency of `h`, the cycle `C` of `G ⊔ H` through `x` has
more than two extremities, and the size `w₂(xy)` is at most the size of every edge of `C`, of `g`
and of `h`. Its two neighbouring edges in `C` are the adjacencies of `g` at `x` and at `y`. -/
def IsMinEdge (g h : WeightedGraph N) (x y : Fin (2 * N)) : Prop :=
  h.1.Adj x y ∧
    2 < Nat.card {v // (g.1 ⊔ h.1).connectedComponentMk v = (g.1 ⊔ h.1).connectedComponentMk x} ∧
    (∀ e ∈ g.1.edgeSet, (∀ v ∈ e, (g.1 ⊔ h.1).Reachable x v) → h.2 s(x, y) ≤ g.2 e) ∧
    (∀ e ∈ h.1.edgeSet, (∀ v ∈ e, (g.1 ⊔ h.1).Reachable x v) → h.2 s(x, y) ≤ h.2 e)

/-! ### Algorithm 1 and its output -/

/-- The code of one operation of a scenario, seven natural numbers. Kind `0` is a wDCJ on the
first genome and kind `1` a wDCJ on the second; both cut the adjacencies `ab` and `cd` and join
`ac`, of size `size₁`, and `bd`, of size `size₂` (`IsCodedWDCJ`). Kind `2` is an indel on the
first genome giving the adjacency `ab` the size `size₁`; then `c`, `d` and `size₂` are unused. -/
structure OpCode where
  /-- The kind of operation: `0` and `1` for wDCJs on the first and second genome, `2` for an
  indel on the first genome. -/
  kind : ℕ
  /-- The first extremity. -/
  a : ℕ
  /-- The second extremity. -/
  b : ℕ
  /-- The third extremity. -/
  c : ℕ
  /-- The fourth extremity. -/
  d : ℕ
  /-- The first size. -/
  size₁ : ℕ
  /-- The second size. -/
  size₂ : ℕ

/-- The wDCJ from `g` to `g'` is the one the code `o` describes: it cuts the two distinct
adjacencies `ab` and `cd` of `g`, where `a, b, c, d` are the extremities with numbers `o.a`,
`o.b`, `o.c`, `o.d`, joins `ac` and `bd`, and gives `ac` the size `o.size₁` and `bd` the size
`o.size₂`. Since a wDCJ keeps all other sizes, `g'` is determined by `g` and `o`. -/
def IsCodedWDCJ (g g' : WeightedGraph N) (o : OpCode) : Prop :=
  IsWDCJ g g' ∧ ∃ a b c d : Fin (2 * N), (a : ℕ) = o.a ∧ (b : ℕ) = o.b ∧ (c : ℕ) = o.c ∧
    (d : ℕ) = o.d ∧ g.1.Adj a b ∧ g.1.Adj c d ∧ s(a, b) ≠ s(c, d) ∧
    g'.1 = g.1.deleteEdges {s(a, b), s(c, d)} ⊔ SimpleGraph.edge a c ⊔ SimpleGraph.edge b d ∧
    g'.2 s(a, c) = o.size₁ ∧ g'.2 s(b, d) = o.size₂

/-- Lines 3–4 of Algorithm 1 on the genome `g`, the other genome being `h`: the wDCJ from `g` to
`g'` is valid (`IsValidWDCJ`) and steady (the imbalance of the breakpoint graph is unchanged), and
it acts on the two neighbouring edges `xx'` and `yy'` of an edge `e_m = xy` of `h` of minimum size
in a non-trivial cycle (`IsMinEdge`). -/
def IsSteadyMinNeighbourWDCJ (h g g' : WeightedGraph N) : Prop :=
  IsValidWDCJ h g g' ∧ bgImbalance g' h = bgImbalance g h ∧
    ∃ x y x' y', IsMinEdge g h x y ∧ g.1.Adj x x' ∧ g.1.Adj y y' ∧ ActsOn g g' s(x, x') s(y, y')

/-- Line 7 of Algorithm 1: all cycles of the breakpoint graph of `g` and `h` are trivial
(`G = H`), and the indel from `g` to `g'` balances the trivial cycle of an adjacency `ab` of size
`w₁(ab) ≠ w₂(ab)`, by giving it the size `w₂(ab)`, which the code `o` records (an indel of size
`|δ| = |w₁(ab) - w₂(ab)|`). -/
def IsBalancingIndel (h g g' : WeightedGraph N) (o : OpCode) : Prop :=
  g.1 = h.1 ∧ IsIndel g g' ∧ ∃ a b : Fin (2 * N), (a : ℕ) = o.a ∧ (b : ℕ) = o.b ∧ g.1.Adj a b ∧
    g.2 s(a, b) ≠ h.2 s(a, b) ∧ o.size₁ = h.2 s(a, b) ∧ g'.1 = g.1 ∧
    g'.2 = Function.update g.2 s(a, b) (h.2 s(a, b))

/-- One step of Algorithm 1 on the pair `p = (g₁, g₂)` of current genomes, performing the
operation coded by `o` and giving `q`: a valid steady wDCJ on `g₁` (kind `0`) or on `g₂`
(kind `1`) on the neighbouring edges of a minimum-size edge of a non-trivial cycle, the other
genome being unchanged (lines 2–5); or, once all cycles are trivial, an indel on `g₁` balancing a
trivial cycle (kind `2`, lines 6–8). -/
def AlgStep (p : WeightedGraph N × WeightedGraph N) (o : OpCode)
    (q : WeightedGraph N × WeightedGraph N) : Prop :=
  (o.kind = 0 ∧ IsCodedWDCJ p.1 q.1 o ∧ IsSteadyMinNeighbourWDCJ p.2 p.1 q.1 ∧ q.2 = p.2) ∨
  (o.kind = 1 ∧ IsCodedWDCJ p.2 q.2 o ∧ IsSteadyMinNeighbourWDCJ p.1 p.2 q.2 ∧ q.1 = p.1) ∨
  (o.kind = 2 ∧ IsBalancingIndel p.2 p.1 q.1 o ∧ q.2 = p.2)

/-- `ps` is the run of Algorithm 1 from `(g, h)` performing the operations coded by `ops`: it
starts at `(g, h)`, has one more pair than `ops` has codes, each pair is obtained from the
previous one by the step (`AlgStep`) coded by the corresponding element of `ops`, and in the last
pair the two genomes coincide, so the breakpoint graph has only balanced trivial cycles and both
loops of the algorithm have ended. -/
def IsAlgRun (g h : WeightedGraph N) (ops : List OpCode)
    (ps : List (WeightedGraph N × WeightedGraph N)) : Prop :=
  ps.head? = some (g, h) ∧ ps.length = ops.length + 1 ∧
    (∀ t ∈ ops.zip (ps.zip ps.tail), AlgStep t.2.1 t.1 t.2.2) ∧ ∀ p ∈ ps.getLast?, p.1 = p.2

open Classical in
/-- The scenario from `g₁` to `g₂` given by a run `ps` of Algorithm 1: the successive first
genomes, then the successive second genomes in reverse order, with repetitions of consecutive
equal genomes removed. It applies the operations on `g₁` in order and then the inverses of those
on `g₂` in reverse order. -/
noncomputable def forwardScenario (ps : List (WeightedGraph N × WeightedGraph N)) :
    List (WeightedGraph N) :=
  (ps.map Prod.fst ++ (ps.map Prod.snd).reverse).destutter (· ≠ ·)

/-- The input of the random-access machine for a pair `x` of weighted adjacency lists: the number
`N` of genes, followed by the three numbers `u, v, w` of each entry `((u, v), w)` of the first
list and then of the second. -/
def ramInput (x : WDCJInput) : List ℕ :=
  x.1.length :: (x.2.1 ++ x.2.2).flatMap fun e => [e.1.1, e.1.2, e.2]

/-- The output of the random-access machine in the state `s`: the accumulator holds the number
`k` of operations, and for `i < k` the registers `7i, …, 7i + 6` hold the code of the `i`-th
operation (`OpCode`). -/
def readOps (s : RAMState) : List OpCode :=
  (List.range s.acc).map fun i => ⟨s.regs (7 * i), s.regs (7 * i + 1), s.regs (7 * i + 2),
    s.regs (7 * i + 3), s.regs (7 * i + 4), s.regs (7 * i + 5), s.regs (7 * i + 6)⟩

/-! ### The theorem -/

/-- **The minimum indel cost of a valid wDCJ scenario is the breakpoint graph imbalance**
(Bulteau, Fertin and Tannier 2016). Let `g = (G, w₁)` and `h = (H, w₂)` be weighted genomes on the
extremities of `N` genes (`IsWeightedGenome`), and write `I(BG(g, h)) = ∑_C |I(C)|`
(`bgImbalance`) for the imbalance of their breakpoint graph `G ⊔ H`.

The DCJ distance formula (`DCJDistanceWanted.dcj_distance`) provides, for `G` and `H`, a `d`
with `2d = 2N - 2C - I` such that at most `d` DCJs transform `G` into `H` and no fewer do; write
`d_DCJ(G, H)` for it. Then:

0. `d_DCJ(G, H) = N - c`, where `c` is the number of cycles of `G ⊔ H`, and a wDCJ scenario
   with indels from `g` to `h` is valid (each wDCJ increases the number of cycles by one) exactly
   when it has `d_DCJ(G, H)` wDCJs, the minimum `n - c`;
1. (Lemma 2) no valid wDCJ decreases the imbalance; a valid wDCJ that keeps it unchanged
   (steady) acts on a bounded pair (`IsBoundedPair`); and every bounded pair is the pair of
   adjacencies cut by some valid steady wDCJ;
2. (Lemma 1) if `e_m = xy` is an adjacency of `h` of minimum size among all edges (of `g` and of
   `h`) of its cycle, and this cycle is non-trivial (`IsMinEdge`), then the two adjacencies
   `xx'` and `yy'` of `g` neighbouring `e_m` form a bounded pair (the case of an adjacency `e_m`
   of `g` is this item for `h` and `g` exchanged);
3. (Corollary 1) every valid wDCJ scenario with indels from `g` to `h` has indel cost
   `c(g, h) ≥ I(BG(g, h))`;
4. (Theorem 1) some valid wDCJ scenario with indels from `g` to `h` has indel cost exactly
   `I(BG(g, h))`, so that the minimum indel cost of a valid scenario is `I(BG(g, h))`;
5. (Algorithm 1 and Theorem 1) Algorithm 1 runs in `O(n log n)` operations: there are a program
   `prog` of the unit-cost random-access machine and a constant `C` such that, for every pair
   `x` of weighted adjacency lists describing weighted genomes `g₁ = firstGenome x` and
   `g₂ = secondGenome x` on `n` genes (`WDCJInput`, genes in unary, `WeightedGenomeList`),
   `prog` started on `ramInput x` halts within `C · (n ⌊log₂ n⌋ + n + 1)` steps, and its output
   `ops` (`readOps`, seven numbers per operation) is the sequence of operations of a run of
   Algorithm 1 from `(g₁, g₂)` (`IsAlgRun`): a first phase of valid steady wDCJs, each on the
   two neighbouring edges of a minimum-size edge of a non-trivial cycle, followed by a second
   phase of indels, each balancing a trivial cycle by an indel on its edge of `g₁`; and the
   scenario from `g₁` to `g₂` that this run yields (`forwardScenario`) is a valid wDCJ scenario
   with indels of indel cost `I(BG(g₁, g₂))`.

The time bound counts instructions of the machine `Cslib.Decidability.ramExecN`, which has
unbounded natural-number registers, indirect addressing and unit-cost additions, subtractions
and zero tests; for `n ≥ 2` the bound is `O(n log n)`, as in the source, which counts operations
on edge weights and on a structure kept sorted by weight. The bound is for the compact output, a
constant number of registers per operation and `O(n)` operations; writing out the genomes of the
scenario (`forwardScenario`), which takes `Θ(n)` space per genome, is not covered by it.

Source: L. Bulteau, G. Fertin and E. Tannier, "Genome rearrangements with indels in intergenes
restrict the scenario space", BMC Bioinformatics 17 (Suppl 14) (2016), 426,
doi:10.1186/s12859-016-1264-6, Statement of the problem, Definition 1, Lemmas 1 and 2,
Corollary 1, Algorithm 1 and Theorem 1. -/
theorem_wanted wdcj_indel_cost_eq_imbalance :
    (∀ {N : ℕ} (g h : WeightedGraph N) (hg : IsWeightedGenome g) (hh : IsWeightedGenome h),
      (((❰dcj_distance❱ g.1 h.1 hg.1 hh.1).choose : ℤ) = N - numCycles g.1 h.1 ∧
        ∀ l, IsScenario g h l →
          (IsValidScenario h l ↔ numWDCJ l = (❰dcj_distance❱ g.1 h.1 hg.1 hh.1).choose)) ∧
      (∀ g', IsValidWDCJ h g g' → bgImbalance g h ≤ bgImbalance g' h) ∧
      (∀ g' e f, IsValidWDCJ h g g' → ActsOn g g' e f → bgImbalance g' h = bgImbalance g h →
        IsBoundedPair g h e f) ∧
      (∀ e f, IsBoundedPair g h e f →
        ∃ g', IsValidWDCJ h g g' ∧ ActsOn g g' e f ∧ bgImbalance g' h = bgImbalance g h) ∧
      (∀ x y, IsMinEdge g h x y →
        ∀ x' y', g.1.Adj x x' → g.1.Adj y y' → IsBoundedPair g h s(x, x') s(y, y')) ∧
      (∀ l, IsScenario g h l → IsValidScenario h l → bgImbalance g h ≤ indelCost l) ∧
      ∃ l, IsScenario g h l ∧ IsValidScenario h l ∧ indelCost l = bgImbalance g h) ∧
    ∃ (prog : List RAMInstr) (C : ℕ), ∀ x : WDCJInput, (∀ b ∈ x.1, b = true) →
      WeightedGenomeList x x.2.1 → WeightedGenomeList x x.2.2 →
      ∃ t ≤ C * (x.1.length * Nat.log 2 x.1.length + x.1.length + 1),
        prog.length ≤ (ramExecN prog t (ramInit (ramInput x))).pc ∧
        ∃ ps, IsAlgRun (firstGenome x) (secondGenome x)
            (readOps (ramExecN prog t (ramInit (ramInput x)))) ps ∧
          (∃ j, (∀ o ∈ (readOps (ramExecN prog t (ramInit (ramInput x)))).take j,
              o.kind = 0 ∨ o.kind = 1) ∧
            ∀ o ∈ (readOps (ramExecN prog t (ramInit (ramInput x)))).drop j, o.kind = 2) ∧
          IsScenario (firstGenome x) (secondGenome x) (forwardScenario ps) ∧
          IsValidScenario (secondGenome x) (forwardScenario ps) ∧
          indelCost (forwardScenario ps) = bgImbalance (firstGenome x) (secondGenome x)

end WantedExt.Biology.IntergeneIndelImbalanceWanted
