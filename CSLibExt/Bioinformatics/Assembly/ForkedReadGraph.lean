/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.StringOverlap
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Forked read graph and unsplittable flow covering

Skums, Mancuso, Artyomenko, Tork, Mandoiu, Khudyakov and Zelikovsky (AmpMCF) reconstruct the
variants of a viral population, and their frequencies, from reads of overlapping amplicons. The
reads of consecutive amplicons are joined when they agree on the overlap; the resulting staged
read graph is made smaller by replacing each complete bipartite block of its edges with a fork
vertex, and the variants are found by covering the forked graph with at most `k` unsplittable
source–sink flows. This module states the read graph, the block lemma, the forked read graph and
the mixed-integer covering program, and proves the properties the page states.

An amplicon (`Amplicon`) is a multiset of reads, each a word over an alphabet `α`, with first and
last genome positions `start < stop` (the page's `end`), every read spanning both, so of length
`stop - start + 1`. The amplicons are `A 0, A 1, …, A (m - 1)`, the page's `A_1, …, A_m` shifted
by one; they form an overlapping set when `start (A i) ≤ start (A (i + 1)) < stop (A i) ≤
stop (A (i + 1))` for `i + 1 < m` (`IsOverlapping`). A read `r` of `A i` precedes a read `r'` of
`A (i + 1)`, the page's `r ≺ r'`, when the suffix of `r` of length
`l = stop (A i) - start (A (i + 1)) + 1` (`overlapLength`) is the prefix of `r'` of that length:
`Cslib.Bioinformatics.Assembly.StringOverlap.OverlapMatch r r' l` (`Precedes`).

The read graph `readGraph A m` is a `Digraph` on `ReadVertex A m`: a source, a sink and one
vertex `read i r _` for each distinct read `r` of `A i`, with the arcs `source → read 0 r _`,
`read (m - 1) r _ → sink` and `read i r _ → read (i + 1) r' _` for `Precedes A i r r'`. Its vertex
weights are the frequencies `readFrequency (A i) r` of the reads in their amplicons. The forked
read graph `forkedGraph A m` keeps the source and sink arcs, deletes the arcs between reads, and
adds a fork vertex `fork i w _` for each overlap word `w` of an arc from stage `i` (`blockKeys`),
with an arc into it from every read of `A i` whose suffix is `w` and an arc out of it to every read
of `A (i + 1)` whose prefix is `w`; `forkedDemand` gives the arc demands.

The covering program is stated for any finite digraph `H` with vertices `s`, `t` and demands `d`.
The flows `g i` and the indicators `f i`, for `i : Fin k`, are functions on the arcs `Arc H`, and
`IsCovering H s t d k g f` collects the constraints (2)–(7) of the source; `coverCost` is the
objective (1), `IsOptimalCovering` its minimality, and `variantFrequency` the normalized flow
value (9). `pathFlow H P c` is the flow of value `c` on the arcs of a vertex list `P` and `0`
elsewhere.

## Main results

* `readFrequency_nonneg`, `readFrequency_le_one`, `sum_readFrequency`: read frequencies lie in
  `[0, 1]`, and those of the distinct reads of a nonempty amplicon add up to `1`.
* `isPathBetween_variantPath`: for an overlapping set of `m ≥ 1` amplicons, a word whose window at
  each amplicon is a read of that amplicon gives a path of the read graph from source to sink.
* `isBicliquePartition_blocks`: the arcs from the reads of `A i` to those of `A (i + 1)` are
  partitioned by vertex-disjoint complete bipartite cliques, one for each overlap word, each with a
  vertex in both amplicons.
* `forkedGraph_stage`, `ForkedVertex.stage_le`, `forkedGraph_isAcyclic`: every arc of the forked
  graph goes from one of the stages `0, 1, …, 2 m` to the next.
* `card_forkedGraph_into_fork`, `card_forkedGraph_out_of_fork`, `card_readGraph_adj_block`: a
  clique with `p` vertices in `A i` and `q` in `A (i + 1)` has `p * q` arcs in the read graph and
  its fork vertex has `p` incoming and `q` outgoing arcs.
* `bijOn_eraseForks`: deleting the fork vertices is a bijection from the source–sink paths of the
  forked graph onto those of the read graph.
* `eq_zero_or_eq_pathFlow_of_flow`, `IsCovering.eq_zero_or_eq_pathFlow`: on a finite acyclic
  digraph with no arc into `s` and none out of `t`, every flow of a solution of the covering
  constraints is `0` or, for a path `P` from `s` to `t` and some `0 < c ≤ 1`, the flow `pathFlow H
  P c`; `IsCovering.forked_eq_zero_or_eq_pathFlow` is the case of the forked read graph.
* `isCovering_pathFlow`, `coverCost_pathFlow`, `IsOptimalCovering.coverCost_le`: conversely, `k`
  source–sink paths with weights in `[0, 1]` whose path flows cover the demands solve the
  constraints, and when `s ≠ t` their cost is the total weight, so an optimal solution costs at
  most that total.
* `IsCovering.readFrequency_le`: in a solution of the covering constraints on the forked read
  graph, the flow out of a read with an arc to the next amplicon, summed over the commodities, is
  at least its frequency, and so is the flow into a read with an arc from the previous amplicon.
* `sum_variantFrequency`, `variantFrequency_nonneg`, `variantFrequency_le_one`,
  `variantFrequency_pathFlow`: the estimated frequencies add up to `1` when the cost is nonzero,
  lie in `[0, 1]` for nonnegative flows, and, when `s ≠ t`, for path flows are the weights divided
  by their sum.

## Notes

* Lengths and positions are natural numbers; `overlapLength` is the page's `l` whenever
  `start (A (i + 1)) ≤ stop (A i)`, as for an overlapping set.
* The frequency of a read in an amplicon with no reads is `0`; the weight of the source and the
  sink is `0`; demands are `0` on the source and sink arcs.
* The fork vertices `fork i w _` are indexed by the words `w ∈ blockKeys A m i`, the same words
  that index the cliques `blocks A m i` of `isBicliquePartition_blocks`.
* Flows and frequencies take values in any linearly ordered field `𝕜`, such as `ℝ` or `ℚ`.
* The companion packing formulation for shotgun reads, which the page only mentions, and the
  algorithms that solve the program are not formalized.

Source: P. Skums, N. Mancuso, A. Artyomenko, B. Tork, I. Mandoiu, Y. Khudyakov and A. Zelikovsky,
"Reconstruction of viral population structure from next-generation sequencing data using
multicommodity flows", *BMC Bioinformatics* 14 (Suppl 9) (2013), S2,
doi:10.1186/1471-2105-14-S9-S2, PMC3698000: Methods, "AmpMCF algorithm", Lemma 1, Figure 1,
Problem 1 and Equations (1)–(9).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.ForkedReadGraph

open Cslib.Bioinformatics.Assembly.StringOverlap
open Finset

variable {α : Type*}

/-! ### Amplicons and the read graph -/

/-- **Amplicon.** A multiset `reads` of reads, words over `α`, that all start at the genome
position `start` and end at the genome position `stop`, with `start < stop`; so every read has
length `stop - start + 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (an
amplicon as a multiset of reads with the same starting and ending positions). -/
structure Amplicon (α : Type*) where
  /-- The reads, with multiplicity. -/
  reads : Multiset (List α)
  /-- The first genome position of every read. -/
  start : ℕ
  /-- The last genome position of every read (the source's `end`). -/
  stop : ℕ
  /-- The first position comes before the last. -/
  start_lt_stop : start < stop
  /-- Every read covers the positions `start, …, stop`. -/
  length_eq : ∀ r ∈ reads, r.length = stop - start + 1

/-- **Overlapping set of amplicons.** The amplicons `A 0, …, A (m - 1)` form an overlapping set
when `(A i).start ≤ (A (i + 1)).start < (A i).stop ≤ (A (i + 1)).stop` for every `i` with
`i + 1 < m`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(overlapped amplicons and overlapping sets). -/
def IsOverlapping (A : ℕ → Amplicon α) (m : ℕ) : Prop :=
  ∀ i, i + 1 < m → (A i).start ≤ (A (i + 1)).start ∧ (A (i + 1)).start < (A i).stop ∧
    (A i).stop ≤ (A (i + 1)).stop

/-- **Overlap length.** `overlapLength A i = (A i).stop - (A (i + 1)).start + 1`, the number of
genome positions shared by the amplicons `A i` and `A (i + 1)` when
`(A (i + 1)).start ≤ (A i).stop` (natural-number subtraction).

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(`l_{i,i+1} = end(A_i) - start(A_{i+1}) + 1`). -/
def overlapLength (A : ℕ → Amplicon α) (i : ℕ) : ℕ :=
  (A i).stop - (A (i + 1)).start + 1

/-- **Consistent reads.** `Precedes A i r r'`, the source's `r ≺ r'`: `r` is a read of `A i`,
`r'` is a read of `A (i + 1)`, and the suffix of `r` of length `overlapLength A i` equals the
prefix of `r'` of that length, both reads being at least that long (`OverlapMatch`).

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (reads
consistent over their overlap). -/
def Precedes [DecidableEq α] (A : ℕ → Amplicon α) (i : ℕ) (r r' : List α) : Prop :=
  r ∈ (A i).reads ∧ r' ∈ (A (i + 1)).reads ∧ OverlapMatch r r' (overlapLength A i)

/-- **Deciding consistency.** `Precedes A i r r'` is decidable for an alphabet with decidable
equality.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
consistency test of two reads). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (i : ℕ) (r r' : List α) :
    Decidable (Precedes A i r r') := by
  unfold Precedes OverlapMatch; infer_instance

/-- **Read-graph vertices.** `ReadVertex A m` has a source, a sink and a vertex `read i r hr` for
each stage `i < m` and each distinct read `r` of `A i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(`V(G) = V_1 ∪ … ∪ V_m ∪ {s, t}`, a vertex for each distinct read). -/
inductive ReadVertex (A : ℕ → Amplicon α) (m : ℕ) where
  /-- The source `s`. -/
  | source : ReadVertex A m
  /-- The sink `t`. -/
  | sink : ReadVertex A m
  /-- The vertex of the read `r` of the amplicon `A i`. -/
  | read (i : Fin m) (r : List α) (hr : r ∈ (A i).reads) : ReadVertex A m
deriving DecidableEq

/-- **Read-graph vertices as an option type.** The bijection that sends `none` to the source,
`some none` to the sink and `some (some ⟨i, r, _⟩)` to the vertex of the read `r` of `A i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
vertices of the read graph). -/
def ReadVertex.equivOption [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) :
    Option (Option (Σ i : Fin m, {r // r ∈ (A i).reads.toFinset})) ≃ ReadVertex A m where
  toFun
    | none => .source
    | some none => .sink
    | some (some ⟨i, r, hr⟩) => .read i r (Multiset.mem_toFinset.1 hr)
  invFun
    | .source => none
    | .sink => some none
    | .read i r hr => some (some ⟨i, r, Multiset.mem_toFinset.2 hr⟩)
  left_inv := by rintro (_ | _ | ⟨i, r, hr⟩) <;> rfl
  right_inv := by rintro (_ | _ | ⟨i, r, hr⟩) <;> rfl

/-- **Finitely many read-graph vertices.** `ReadVertex A m` is finite, through
`ReadVertex.equivOption`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
read graph of finitely many reads). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : Fintype (ReadVertex A m) :=
  Fintype.ofEquiv _ (ReadVertex.equivOption A m)

/-- **Amplicon of a vertex.** `x.amplicon` is `some i` for the vertex `read i r hr` of the stage
`V_i` and `none` for the source and the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
stages `V_i` of the read graph). -/
def ReadVertex.amplicon {A : ℕ → Amplicon α} {m : ℕ} : ReadVertex A m → Option ℕ
  | .read i _ _ => some i
  | _ => none

/-- **Read graph.** The digraph on `ReadVertex A m` whose arcs are `source → read i r _` for
`i = 0`, `read i r _ → sink` for `i + 1 = m`, and `read i r _ → read j r' _` for `j = i + 1` and
`Precedes A i r r'`; there are no other arcs.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
`(m + 2)`-staged read graph `G`). -/
def readGraph [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : Digraph (ReadVertex A m) where
  Adj x y := match x, y with
    | .source, .read i _ _ => i.val = 0
    | .read i _ _, .sink => i.val + 1 = m
    | .read i r _, .read j r' _ => j.val = i.val + 1 ∧ Precedes A i r r'
    | _, _ => False

/-- **Deciding read-graph arcs.** The arcs of `readGraph A m` are decidable for an alphabet with
decidable equality.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
edges of the read graph). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : DecidableRel (readGraph A m).Adj :=
  fun x y => by cases x <;> cases y <;> dsimp only [readGraph] <;> infer_instance

/-- **Read arcs.** `read i r _ → read j r' _` is an arc of the read graph exactly when
`j = i + 1` and the suffix of `r` of length `overlapLength A i` is the prefix of `r'` of that
length (`OverlapMatch`).

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (edges
`(u, v)` with `r_u ≺ r_v`). -/
theorem readGraph_adj_read_read [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} {i j : Fin m}
    {r r' : List α} {hr : r ∈ (A i).reads} {hr' : r' ∈ (A j).reads} :
    (readGraph A m).Adj (.read i r hr) (.read j r' hr') ↔
      j.val = i.val + 1 ∧ OverlapMatch r r' (overlapLength A i) := by
  constructor
  · rintro ⟨h, -, -, ho⟩; exact ⟨h, ho⟩
  · rintro ⟨h, ho⟩
    refine ⟨h, hr, ?_, ho⟩
    rw [← h]; exact hr'

/-- **Stage of a vertex.** `x.stage` is `0` for the source, `i + 1` for a read of `A i` and
`m + 1` for the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
stages of the `(m + 2)`-staged read graph). -/
def ReadVertex.stage {A : ℕ → Amplicon α} {m : ℕ} : ReadVertex A m → ℕ
  | .source => 0
  | .read i _ _ => i + 1
  | .sink => m + 1

/-- **Arcs of the read graph join consecutive stages.** Every arc `x → y` of `readGraph A m` has
`y.stage = x.stage + 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
read graph is `(m + 2)`-staged). -/
theorem readGraph_stage [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} {x y : ReadVertex A m}
    (h : (readGraph A m).Adj x y) : y.stage = x.stage + 1 := by
  cases x <;> cases y <;> simp_all [readGraph, ReadVertex.stage]

private theorem isAcyclic_of_stage {V : Type*} (G : Digraph V) (σ : V → ℕ)
    (h : ∀ x y, G.Adj x y → σ x < σ y) : G.IsAcyclic := by
  intro v hv
  have key : ∀ a b, Relation.TransGen G.Adj a b → σ a < σ b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)
  exact lt_irrefl _ (key v v hv)

/-- **The read graph is acyclic.** No vertex of `readGraph A m` reaches itself by a walk of
positive length.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
read graph is staged). -/
theorem readGraph_isAcyclic [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) :
    (readGraph A m).IsAcyclic :=
  isAcyclic_of_stage _ ReadVertex.stage fun x y h => by rw [readGraph_stage h]; omega

/-! ### Read frequencies -/

section Frequency

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Read frequency.** The frequency of the read `r` in the amplicon `A`: the multiplicity of `r`
in `A.reads` divided by the number of reads of `A` (so `0` when `A` has no reads).

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`c(v)`,
the frequency of the read of `v` in its amplicon). -/
def readFrequency [DecidableEq α] (A : Amplicon α) (r : List α) : 𝕜 :=
  (A.reads.count r : 𝕜) / (Multiset.card A.reads : 𝕜)

/-- **Read frequencies are nonnegative.** `0 ≤ readFrequency A r`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(`c : V_1 ∪ … ∪ V_m → [0, 1]`). -/
theorem readFrequency_nonneg [DecidableEq α] (A : Amplicon α) (r : List α) :
    0 ≤ (readFrequency A r : 𝕜) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Read frequencies are at most one.** `readFrequency A r ≤ 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(`c : V_1 ∪ … ∪ V_m → [0, 1]`). -/
theorem readFrequency_le_one [DecidableEq α] (A : Amplicon α) (r : List α) :
    (readFrequency A r : 𝕜) ≤ 1 := by
  unfold readFrequency
  rcases Nat.eq_zero_or_pos (Multiset.card A.reads) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Multiset.count_le_card r A.reads

/-- **Read frequencies add up to one.** For an amplicon `A` with at least one read, the
frequencies of its distinct reads add up to `1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`c(v)`
as the frequency of a read within its amplicon). -/
theorem sum_readFrequency [DecidableEq α] (A : Amplicon α) (hA : A.reads ≠ 0) :
    ∑ r ∈ A.reads.toFinset, (readFrequency A r : 𝕜) = 1 := by
  unfold readFrequency
  rw [← Finset.sum_div, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
  exact div_self (by simpa using hA)

/-- **Vertex weight.** The weight `c(x)` of a read-graph vertex: `readFrequency (A i) r` for the
vertex `read i r _`, and `0` for the source and the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
vertex weights `c` of the read graph). -/
def ReadVertex.weight [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} : ReadVertex A m → 𝕜
  | .read i r _ => readFrequency (A i) r
  | _ => 0

end Frequency

/-! ### Variants as source–sink paths -/

/-- **Window of a word.** The subword of `h` at the genome positions `A.start, …, A.stop` of the
amplicon `A`: `h` with its first `A.start` letters dropped, cut to `A.stop - A.start + 1`
letters.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
read that a full-length variant gives in an amplicon). -/
def window (h : List α) (A : Amplicon α) : List α :=
  (h.drop A.start).take (A.stop - A.start + 1)

/-- **Path of a variant.** For a word `h` whose window at every amplicon `A i`, `i < m`, is a read
of `A i`, the vertex list `source, read 0 (window h (A 0)) _, …,
read (m - 1) (window h (A (m - 1))) _, sink`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (a
full-size quasispecies with a read from each amplicon as an `(s, t)`-path). -/
def variantPath [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) (h : List α)
    (hh : ∀ i : Fin m, window h (A i) ∈ (A i).reads) : List (ReadVertex A m) :=
  .source :: ((List.ofFn fun i => .read i (window h (A i)) (hh i)) ++ [.sink])

/-- **Windows of consecutive amplicons agree.** For an overlapping set of `m` amplicons, `i + 1 <
m`, and a word `h` whose windows at `A i` and `A (i + 1)` are reads of these amplicons, the
suffix of the first window of length `overlapLength A i` is the prefix of the second of that
length.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (reads
of one quasispecies are consistent over their overlaps). -/
theorem overlapMatch_window [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}
    (hA : IsOverlapping A m) {i : ℕ} (hi : i + 1 < m) (h : List α)
    (h₁ : window h (A i) ∈ (A i).reads) (h₂ : window h (A (i + 1)) ∈ (A (i + 1)).reads) :
    OverlapMatch (window h (A i)) (window h (A (i + 1))) (overlapLength A i) := by
  obtain ⟨hs, hse, he⟩ := hA i hi
  have l₁ := (A i).length_eq _ h₁
  have l₂ := (A (i + 1)).length_eq _ h₂
  have hlt := (A (i + 1)).start_lt_stop
  unfold overlapLength
  refine ⟨by omega, by omega, ?_⟩
  rw [l₁]
  unfold window
  rw [List.drop_take, List.drop_drop, List.take_take]
  have e₁ : (A i).start + ((A i).stop - (A i).start + 1 - ((A i).stop - (A (i + 1)).start + 1)) =
      (A (i + 1)).start := by omega
  have e₂ : (A i).stop - (A i).start + 1 - ((A i).stop - (A i).start + 1 -
      ((A i).stop - (A (i + 1)).start + 1)) = (A i).stop - (A (i + 1)).start + 1 := by omega
  have e₃ : min ((A i).stop - (A (i + 1)).start + 1)
      ((A (i + 1)).stop - (A (i + 1)).start + 1) = (A i).stop - (A (i + 1)).start + 1 := by
    omega
  rw [e₁, e₂, e₃]

private theorem isChain_variantPath [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}
    (hA : IsOverlapping A m) (hm : 0 < m) (h : List α)
    (hh : ∀ i : Fin m, window h (A i) ∈ (A i).reads) :
    (variantPath A m h hh).IsChain (readGraph A m).Adj := by
  have hf : (List.ofFn fun i : Fin m =>
      (ReadVertex.read i (window h (A i)) (hh i) : ReadVertex A m)).IsChain
      (readGraph A m).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_ofFn] at hk
    simp only [List.getElem_ofFn, readGraph, Precedes]
    exact ⟨by simp, hh ⟨k, by omega⟩, hh ⟨k + 1, hk⟩,
      overlapMatch_window hA hk h (hh ⟨k, by omega⟩) (hh ⟨k + 1, hk⟩)⟩
  unfold variantPath
  rw [List.isChain_cons, List.isChain_append]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨?_, hf, List.isChain_singleton _, ?_⟩
  · simp [List.ofFn_succ, readGraph]
  · rw [List.ofFn_succ']
    simp [readGraph]

/-- **A variant is a source–sink path.** For an overlapping set of `m ≥ 1` amplicons and a word
`h` whose window at every amplicon `A i`, `i < m`, is a read of `A i`, `variantPath A m h hh` is a
path of the read graph from the source to the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (every
full-size quasispecies with a sequenced read from each amplicon corresponds to an `(s, t)`-path in
`G`). -/
theorem isPathBetween_variantPath [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}
    (hA : IsOverlapping A m) (hm : 0 < m) (h : List α)
    (hh : ∀ i : Fin m, window h (A i) ∈ (A i).reads) :
    (readGraph A m).IsPathBetween .source .sink (variantPath A m h hh) := by
  have hc := isChain_variantPath hA hm h hh
  refine ⟨⟨hc, by simp [variantPath], by
    rw [variantPath, ← List.cons_append, List.getLast?_append]; simp⟩,
    (readGraph_isAcyclic A m).nodup_of_isChain hc⟩

/-! ### Bipartite cliques of consistent reads -/

/-- **Overlap words.** For `i + 1 < m`, the words `w` that are the suffix of length
`overlapLength A i` of some read `r` of `A i` with `Precedes A i r r'` for some read `r'` of
`A (i + 1)`; empty when `i + 1 ≥ m`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
overlaps along which consecutive reads are consistent). -/
def blockKeys [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ) : Finset (List α) :=
  if i + 1 < m then
    (((A i).reads.toFinset ×ˢ (A (i + 1)).reads.toFinset).filter
      fun p => Precedes A i p.1 p.2).image
      fun p => p.1.drop (p.1.length - overlapLength A i)
  else ∅

/-- **Membership in the overlap words.** `w ∈ blockKeys A m i` exactly when `i + 1 < m` and some
reads `r`, `r'` have `Precedes A i r r'` with `w` the suffix of `r` of length
`overlapLength A i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(consistent overlaps of `A_i` and `A_{i+1}`). -/
theorem mem_blockKeys [DecidableEq α] {A : ℕ → Amplicon α} {m i : ℕ} {w : List α} :
    w ∈ blockKeys A m i ↔ i + 1 < m ∧
      ∃ r r', Precedes A i r r' ∧ r.drop (r.length - overlapLength A i) = w := by
  unfold blockKeys
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Multiset.mem_toFinset,
      Prod.exists, h, true_and]
    constructor
    · rintro ⟨r, r', ⟨-, hp⟩, rfl⟩
      exact ⟨r, r', hp, rfl⟩
    · rintro ⟨r, r', hp, rfl⟩
      exact ⟨r, r', ⟨⟨hp.1, hp.2.1⟩, hp⟩, rfl⟩
  · simp [h]

/-- **Membership in a block.** `InBlock i w x` holds for a vertex `read j r _` when either
`j = i` and `w` is the suffix of `r` of length `overlapLength A i`, or `j = i + 1` and `w` is the
prefix of `r` of that length, `r` being at least that long; it fails for the source and the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the reads of `A_i ∪ A_{i+1}` that share an overlap). -/
def InBlock [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} (i : ℕ) (w : List α) :
    ReadVertex A m → Prop
  | .read j r _ =>
      (j.val = i ∧ overlapLength A i ≤ r.length ∧ r.drop (r.length - overlapLength A i) = w) ∨
      (j.val = i + 1 ∧ overlapLength A i ≤ r.length ∧ r.take (overlapLength A i) = w)
  | _ => False

/-- **Deciding block membership.** `InBlock i w` is a decidable predicate on read-graph vertices.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the blocks of consistent reads). -/
instance [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} (i : ℕ) (w : List α) :
    DecidablePred (InBlock (A := A) (m := m) i w) :=
  fun x => by cases x <;> dsimp only [InBlock] <;> infer_instance

/-- **Block of an overlap word.** The vertices `x` of the read graph with `InBlock i w x`: the
reads of `A i` whose suffix of length `overlapLength A i` is `w` and the reads of `A (i + 1)`
whose prefix of that length is `w`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the bipartite clique of a consistent overlap). -/
def block [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ) (w : List α) :
    Finset (ReadVertex A m) :=
  Finset.univ.filter (InBlock i w)

/-- **Blocks of a stage.** The blocks `block A m i w` of the overlap words
`w ∈ blockKeys A m i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the disjoint bipartite cliques between `A_i` and `A_{i+1}`). -/
def blocks [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ) : Finset (Finset (ReadVertex A m)) :=
  (blockKeys A m i).image (block A m i)

/-- **Bipartite clique.** A finite set `C` of read-graph vertices is a bipartite clique at stage
`i` when every vertex of `C` is a read of `A i` or of `A (i + 1)`, and every vertex of `C` in
`A i` has an arc to every vertex of `C` in `A (i + 1)`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(bipartite cliques `C ⊆ V_i ∪ V_{i+1}` of `G`). -/
def IsBipartiteClique [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ)
    (C : Finset (ReadVertex A m)) : Prop :=
  (∀ x ∈ C, x.amplicon = some i ∨ x.amplicon = some (i + 1)) ∧
    ∀ x ∈ C, ∀ y ∈ C, x.amplicon = some i → y.amplicon = some (i + 1) → (readGraph A m).Adj x y

set_option synthInstance.maxSize 512 in
/-- **Deciding bipartite cliques.** `IsBipartiteClique A m i C` is decidable.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(bipartite cliques of `G`). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ) (C : Finset (ReadVertex A m)) :
    Decidable (IsBipartiteClique A m i C) := by
  unfold IsBipartiteClique
  refine @instDecidableAnd _ _ ?_ ?_ <;> infer_instance

/-- **Partition of a stage's arcs into bipartite cliques.** A family `P` of finite vertex sets
such that every `C ∈ P` is a bipartite clique at stage `i` with a vertex in `A i` and a vertex in
`A (i + 1)`, distinct members of `P` are disjoint, and a read `x` of `A i` has an arc to a read
`y` of `A (i + 1)` exactly when some `C ∈ P` contains both.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (consistent overlaps correspond to disjoint bipartite cliques). -/
def IsBicliquePartition [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ)
    (P : Finset (Finset (ReadVertex A m))) : Prop :=
  (∀ C ∈ P, IsBipartiteClique A m i C ∧ (∃ x ∈ C, x.amplicon = some i) ∧
      ∃ y ∈ C, y.amplicon = some (i + 1)) ∧
    (∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D) ∧
    ∀ x y : ReadVertex A m, x.amplicon = some i → y.amplicon = some (i + 1) →
      ((readGraph A m).Adj x y ↔ ∃ C ∈ P, x ∈ C ∧ y ∈ C)

set_option synthInstance.maxSize 512 in
/-- **Deciding clique partitions.** `IsBicliquePartition A m i P` is decidable.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1. -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m i : ℕ) (P : Finset (Finset (ReadVertex A m))) :
    Decidable (IsBicliquePartition A m i P) := by
  unfold IsBicliquePartition
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_) <;> infer_instance

section Blocks

variable [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}

/-- **Reads of the first amplicon in a block.** For `j = i`, the vertex `read j r _` lies in
`block A m i w` exactly when `overlapLength A i ≤ r.length` and the suffix of `r` of length
`overlapLength A i` is `w`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the side `C ∩ V_i` of a clique). -/
theorem mem_block_left {i : ℕ} {w : List α} {j : Fin m} {r : List α} {hr : r ∈ (A j).reads}
    (hj : j.val = i) :
    ReadVertex.read j r hr ∈ block A m i w ↔
      overlapLength A i ≤ r.length ∧ r.drop (r.length - overlapLength A i) = w := by
  simp [block, InBlock, hj]

/-- **Reads of the second amplicon in a block.** For `j = i + 1`, the vertex `read j r _` lies in
`block A m i w` exactly when `overlapLength A i ≤ r.length` and the prefix of `r` of length
`overlapLength A i` is `w`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the side `C ∩ V_{i+1}` of a clique). -/
theorem mem_block_right {i : ℕ} {w : List α} {j : Fin m} {r : List α} {hr : r ∈ (A j).reads}
    (hj : j.val = i + 1) :
    ReadVertex.read j r hr ∈ block A m i w ↔
      overlapLength A i ≤ r.length ∧ r.take (overlapLength A i) = w := by
  simp [block, InBlock, hj]

/-- **Blocks lie in two consecutive stages.** Every vertex of `block A m i w` is a read of `A i`
or of `A (i + 1)`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(`C ⊆ V_i ∪ V_{i+1}`). -/
theorem amplicon_of_mem_block {i : ℕ} {w : List α} {x : ReadVertex A m}
    (hx : x ∈ block A m i w) : x.amplicon = some i ∨ x.amplicon = some (i + 1) := by
  cases x with
  | read j r hr =>
    simp only [block, InBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [ReadVertex.amplicon, h]
  | _ => simp [block, InBlock] at hx

/-- **Blocks are complete.** A read `x` of `A i` and a read `y` of `A (i + 1)` in the same block
`block A m i w` are joined by an arc `x → y` of the read graph.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (each block is a complete bipartite clique). -/
theorem readGraph_adj_of_mem_block {i : ℕ} {w : List α} {x y : ReadVertex A m}
    (hx : x ∈ block A m i w) (hy : y ∈ block A m i w) (hxi : x.amplicon = some i)
    (hyi : y.amplicon = some (i + 1)) : (readGraph A m).Adj x y := by
  cases x with
  | read a r hr =>
    cases y with
    | read b r' hr' =>
      simp only [ReadVertex.amplicon, Option.some.injEq] at hxi hyi
      rw [mem_block_left hxi] at hx
      rw [mem_block_right hyi] at hy
      rw [readGraph_adj_read_read]
      subst hxi
      exact ⟨hyi, hx.1, hy.1, hx.2.trans hy.2.symm⟩
    | _ => simp [ReadVertex.amplicon] at hyi
  | _ => simp [ReadVertex.amplicon] at hxi

/-- **Blocks are bipartite cliques.** `block A m i w` is a bipartite clique at stage `i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1. -/
theorem isBipartiteClique_block (i : ℕ) (w : List α) :
    IsBipartiteClique A m i (block A m i w) :=
  ⟨fun _ hx => amplicon_of_mem_block hx,
    fun _ hx _ hy hxi hyi => readGraph_adj_of_mem_block hx hy hxi hyi⟩

/-- **A vertex lies in one block of a stage.** If a vertex lies in `block A m i w` and in
`block A m i w'`, then `w = w'`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1 (the cliques are disjoint). -/
theorem eq_of_mem_block {i : ℕ} {w w' : List α} {x : ReadVertex A m}
    (hx : x ∈ block A m i w) (hx' : x ∈ block A m i w') : w = w' := by
  cases x with
  | read j r hr =>
    simp only [block, InBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    rcases hx with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ <;> rcases hx' with ⟨h', -, h''⟩ | ⟨h', -, h''⟩
    · exact h''
    · omega
    · omega
    · exact h''
  | _ => simp [block, InBlock] at hx

/-- **Lemma: consistency partitions the arcs into bipartite cliques.** For every stage `i`, the
blocks `blocks A m i` of the overlap words partition the arcs from the reads of `A i` to the reads
of `A (i + 1)`: each is a bipartite clique with a vertex in both amplicons, distinct blocks are
disjoint, and a read of `A i` has an arc to a read of `A (i + 1)` exactly when a block contains
both.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Lemma 1. -/
theorem isBicliquePartition_blocks (i : ℕ) : IsBicliquePartition A m i (blocks A m i) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [blocks, Finset.mem_image]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hi, r, r', ⟨hr, hr', ho⟩, rfl⟩ := mem_blockKeys.1 hw
    refine ⟨isBipartiteClique_block i _, ⟨.read ⟨i, by omega⟩ r hr, ?_, rfl⟩,
      ⟨.read ⟨i + 1, hi⟩ r' hr', ?_, rfl⟩⟩
    · exact (mem_block_left (i := i) rfl).2 ⟨ho.1, rfl⟩
    · exact (mem_block_right (i := i) rfl).2 ⟨ho.2.1, ho.2.2.symm⟩
  · simp only [blocks, Finset.mem_image]
    rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (by rw [eq_of_mem_block hx hx'])
  · intro x y hxi hyi
    constructor
    · intro hxy
      cases x with
      | read a r hr =>
        cases y with
        | read b r' hr' =>
          simp only [ReadVertex.amplicon, Option.some.injEq] at hxi hyi
          rw [readGraph_adj_read_read] at hxy
          subst hxi
          refine ⟨block A m a (r.drop (r.length - overlapLength A a)), ?_, ?_, ?_⟩
          · refine Finset.mem_image.2 ⟨_, mem_blockKeys.2 ⟨by omega, r, r', ⟨hr, ?_, hxy.2⟩, rfl⟩,
              rfl⟩
            rw [← hyi]; exact hr'
          · rw [mem_block_left rfl]; exact ⟨hxy.2.1, rfl⟩
          · rw [mem_block_right hyi]; exact ⟨hxy.2.2.1, hxy.2.2.2.symm⟩
        | _ => simp [ReadVertex.amplicon] at hyi
      | _ => simp [ReadVertex.amplicon] at hxi
    · rintro ⟨C, hC, hx, hy⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hC
      exact readGraph_adj_of_mem_block hx hy hxi hyi

end Blocks

/-! ### The forked read graph -/

/-- **Forked-graph vertices.** `ForkedVertex A m` has a vertex `base x` for each read-graph vertex
`x` and a fork vertex `fork i w hw` for each stage `i < m` and each overlap word
`w ∈ blockKeys A m i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Figure 1 (a new fork vertex for each bipartite clique). -/
inductive ForkedVertex [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) where
  /-- A vertex of the read graph. -/
  | base (x : ReadVertex A m) : ForkedVertex A m
  /-- The fork vertex of the clique `block A m i w`. -/
  | fork (i : Fin m) (w : List α) (hw : w ∈ blockKeys A m i) : ForkedVertex A m

/-- **Forked-graph vertices as a sum type.** The bijection that sends `Sum.inl x` to `base x` and
`Sum.inr ⟨i, w, hw⟩` to `fork i w hw`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
vertices of the forked read graph). -/
def ForkedVertex.equivSum [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) :
    ReadVertex A m ⊕ (Σ i : Fin m, {w // w ∈ blockKeys A m i}) ≃ ForkedVertex A m where
  toFun
    | .inl x => .base x
    | .inr ⟨i, w, hw⟩ => .fork i w hw
  invFun
    | .base x => .inl x
    | .fork i w hw => .inr ⟨i, w, hw⟩
  left_inv := by rintro (_ | ⟨_, _, _⟩) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- **Deciding equality of forked-graph vertices.** Equality on `ForkedVertex A m` is decidable,
through `ForkedVertex.equivSum`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
vertices of the forked read graph). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : DecidableEq (ForkedVertex A m) :=
  (ForkedVertex.equivSum A m).symm.decidableEq

/-- **Finitely many forked-graph vertices.** `ForkedVertex A m` is finite, through
`ForkedVertex.equivSum`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
vertices of the forked read graph). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : Fintype (ForkedVertex A m) :=
  Fintype.ofEquiv _ (ForkedVertex.equivSum A m)

/-- **Forked read graph.** The digraph on `ForkedVertex A m` with the arcs `base x → base y` for
the arcs `x → y` of the read graph with `x` the source or `y` the sink, the arcs
`base x → fork i w _` for the reads `x` of `A i` in `block A m i w`, and the arcs
`fork i w _ → base y` for the reads `y` of `A (i + 1)` in `block A m i w`; there are no other
arcs.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Figure 1 (the forked read graph `H`). -/
def forkedGraph [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : Digraph (ForkedVertex A m) where
  Adj x y := match x, y with
    | .base u, .base v => (readGraph A m).Adj u v ∧ (u = .source ∨ v = .sink)
    | .base u, .fork i w _ => u.amplicon = some i.val ∧ u ∈ block A m i w
    | .fork i w _, .base v => v.amplicon = some (i.val + 1) ∧ v ∈ block A m i w
    | .fork .., .fork .. => False

/-- **Deciding forked-graph arcs.** The arcs of `forkedGraph A m` are decidable.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
edges `E(H)`). -/
instance [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) : DecidableRel (forkedGraph A m).Adj :=
  fun x y => by cases x <;> cases y <;> dsimp only [forkedGraph] <;> infer_instance

/-- **Stage of a forked-graph vertex.** `0` for the source, `2 i + 1` for a read of `A i`,
`2 i + 2` for a fork vertex of stage `i`, and `2 m` for the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`H`
is a `(2m + 1)`-staged directed graph). -/
def ForkedVertex.stage [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} : ForkedVertex A m → ℕ
  | .base .source => 0
  | .base (.read i _ _) => 2 * i.val + 1
  | .base .sink => 2 * m
  | .fork i _ _ => 2 * i.val + 2

/-- **Erasing a fork.** `x.toBase?` is `some y` for `x = base y` and `none` for a fork vertex.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
paths of `H` and `G`). -/
def ForkedVertex.toBase? [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} :
    ForkedVertex A m → Option (ReadVertex A m)
  | .base x => some x
  | .fork .. => none

/-- **Erasing the forks of a vertex list.** The read-graph vertices of a list of forked-graph
vertices, in order, with the fork vertices deleted.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (every
full-size quasispecies corresponds to an `(s, t)`-path in `H`, as in `G`). -/
def eraseForks [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ} (p : List (ForkedVertex A m)) :
    List (ReadVertex A m) :=
  p.filterMap ForkedVertex.toBase?

/-- **Demands of the forked graph.** `d(base x, fork) = c(x)`, `d(fork, base y) = c(y)` for the
vertex weights `c = ReadVertex.weight`, and `d = 0` on all other pairs, in particular on the
source and sink arcs.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
edge weight function `d` of `H`). -/
def forkedDemand {𝕜 : Type*} [Field 𝕜] [DecidableEq α] (A : ℕ → Amplicon α) (m : ℕ) :
    ForkedVertex A m → ForkedVertex A m → 𝕜
  | .base u, .fork .. => u.weight
  | .fork .., .base v => v.weight
  | _, _ => 0

section ForkedGraph

variable [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}

/-- **Arcs of the forked graph join consecutive stages.** Every arc `x → y` of `forkedGraph A m`
has `y.stage = x.stage + 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`H`
is a `(2m + 1)`-staged directed graph). -/
theorem forkedGraph_stage {x y : ForkedVertex A m} (h : (forkedGraph A m).Adj x y) :
    y.stage = x.stage + 1 := by
  rcases x with (_ | _ | ⟨a, r, hr⟩) | ⟨a, w, hw⟩ <;>
    rcases y with (_ | _ | ⟨b, r', hr'⟩) | ⟨b, w', hw'⟩ <;>
    simp_all [forkedGraph, readGraph, ForkedVertex.stage, ReadVertex.amplicon] <;> omega

/-- **The forked graph has `2 m + 1` stages.** Every vertex of `forkedGraph A m` has stage at most
`2 m`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`H`
is a `(2m + 1)`-staged directed graph). -/
theorem ForkedVertex.stage_le (x : ForkedVertex A m) : x.stage ≤ 2 * m := by
  rcases x with (_ | _ | ⟨a, r, hr⟩) | ⟨a, w, hw⟩
  · simp [ForkedVertex.stage]
  · simp [ForkedVertex.stage]
  · simp only [ForkedVertex.stage]; omega
  · have := (mem_blockKeys.1 hw).1
    simp only [ForkedVertex.stage]; omega

/-- **The forked graph is acyclic.** No vertex of `forkedGraph A m` reaches itself by a walk of
positive length.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`H`
is staged). -/
theorem forkedGraph_isAcyclic : (forkedGraph A m).IsAcyclic :=
  isAcyclic_of_stage _ ForkedVertex.stage fun x y h => by rw [forkedGraph_stage h]; omega

/-- **No arc enters the source.** No vertex of `forkedGraph A m` has an arc to `base source`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
arcs at the source are `s → V_1`). -/
theorem not_forkedGraph_adj_source (x : ForkedVertex A m) :
    ¬ (forkedGraph A m).Adj x (.base .source) := by
  rcases x with (_ | _ | _) | _ <;> simp [forkedGraph, readGraph, ReadVertex.amplicon]

/-- **No arc leaves the sink.** `base sink` has no arc in `forkedGraph A m`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
arcs at the sink are `V_m → t`). -/
theorem not_forkedGraph_adj_sink (y : ForkedVertex A m) :
    ¬ (forkedGraph A m).Adj (.base .sink) y := by
  rcases y with (_ | _ | _) | _ <;> simp [forkedGraph, readGraph, ReadVertex.amplicon]

/-- **Arcs out of a fork.** The arcs out of `fork i w _` go exactly to the vertices `base y` for
the reads `y` of `A (i + 1)` in `block A m i w`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm"
(the edges `(v_fork, v)` for `v ∈ C ∩ A_{i+1}`). -/
theorem forkedGraph_adj_fork_iff {i : Fin m} {w : List α} {hw : w ∈ blockKeys A m i}
    {y : ForkedVertex A m} : (forkedGraph A m).Adj (.fork i w hw) y ↔
      ∃ v, y = .base v ∧ v.amplicon = some (i.val + 1) ∧ v ∈ block A m i w := by
  rcases y with v | _
  · simp [forkedGraph]
  · simp [forkedGraph]

private theorem readGraph_adj_of_fork {u v : ReadVertex A m} {i : Fin m} {w : List α}
    {hw : w ∈ blockKeys A m i} (h₁ : (forkedGraph A m).Adj (.base u) (.fork i w hw))
    (h₂ : (forkedGraph A m).Adj (.fork i w hw) (.base v)) : (readGraph A m).Adj u v :=
  readGraph_adj_of_mem_block h₁.2 h₂.2 h₁.1 h₂.1

private theorem fork_eq_of_adj {u : ReadVertex A m} {i i' : Fin m} {w w' : List α}
    {hw : w ∈ blockKeys A m i} {hw' : w' ∈ blockKeys A m i'}
    (h : (forkedGraph A m).Adj (.base u) (.fork i w hw))
    (h' : (forkedGraph A m).Adj (.base u) (.fork i' w' hw')) :
    (ForkedVertex.fork i w hw : ForkedVertex A m) = .fork i' w' hw' := by
  obtain ⟨hi, hu⟩ := h
  obtain ⟨hi', hu'⟩ := h'
  have e : i = i' := Fin.ext (Option.some.inj (hi.symm.trans hi'))
  subst e
  have := eq_of_mem_block hu hu'
  subst this
  rfl

private theorem not_adj_base_of_fork {u v : ReadVertex A m} {i : Fin m} {w : List α}
    {hw : w ∈ blockKeys A m i} (h : (forkedGraph A m).Adj (.base u) (.base v))
    (h₁ : (forkedGraph A m).Adj (.base u) (.fork i w hw))
    (h₂ : (forkedGraph A m).Adj (.fork i w hw) (.base v)) : False := by
  obtain ⟨-, hst⟩ := h
  rcases hst with rfl | rfl
  · simp [forkedGraph, ReadVertex.amplicon] at h₁
  · simp [forkedGraph, ReadVertex.amplicon] at h₂

end ForkedGraph

/-! ### Paths of the forked graph -/

section Paths

variable [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}

private theorem eraseForks_cons_base (x : ReadVertex A m) (l : List (ForkedVertex A m)) :
    eraseForks (.base x :: l) = x :: eraseForks l := rfl

private theorem eraseForks_cons_fork (i : Fin m) (w : List α) (hw : w ∈ blockKeys A m i)
    (l : List (ForkedVertex A m)) : eraseForks (.fork i w hw :: l) = eraseForks l := rfl

private theorem getLast?_eraseForks {l : List (ForkedVertex A m)} {v : ReadVertex A m}
    (h : l.getLast? = some (.base v)) : (eraseForks l).getLast? = some v := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp [eraseForks, List.filterMap_append, ForkedVertex.toBase?]

private theorem eraseForks_ne_nil {l : List (ForkedVertex A m)} (hne : l ≠ [])
    (hl : ∀ y ∈ l.getLast?, ∃ v, y = .base v) : eraseForks l ≠ [] := by
  obtain ⟨v, hv⟩ := hl _ (List.getLast?_eq_some_getLast hne)
  have := getLast?_eraseForks ((List.getLast?_eq_some_getLast hne).trans (congrArg _ hv))
  intro h; simp [h] at this

private theorem isChain_eraseForks (n : ℕ) : ∀ (l : List (ForkedVertex A m)), l.length ≤ n →
    ∀ u : ReadVertex A m, (ForkedVertex.base u :: l).IsChain (forkedGraph A m).Adj →
    (∀ y ∈ l.getLast?, ∃ v, y = .base v) →
    (u :: eraseForks l).IsChain (readGraph A m).Adj := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn u hc hl
  match l, hc, hl with
  | [], _, _ => exact List.isChain_singleton _
  | .base v :: l', hc, hl =>
    rw [List.isChain_cons_cons] at hc
    rw [eraseForks_cons_base, List.isChain_cons_cons]
    refine ⟨hc.1.1, ih l'.length (by simp at hn; omega) l' le_rfl v hc.2 ?_⟩
    intro y hy
    rcases l' with _ | ⟨z, l₂⟩
    · simp at hy
    · exact hl y (by rwa [List.getLast?_cons_cons])
  | .fork i w hw :: [], _, hl => simp at hl
  | .fork i w hw :: y :: l₂, hc, hl =>
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
    obtain ⟨v, rfl, -⟩ := forkedGraph_adj_fork_iff.1 hc.2.1
    rw [eraseForks_cons_fork, eraseForks_cons_base, List.isChain_cons_cons]
    refine ⟨readGraph_adj_of_fork hc.1 hc.2.1, ih l₂.length (by simp at hn; omega) l₂ le_rfl
      v hc.2.2 ?_⟩
    intro y hy
    rcases l₂ with _ | ⟨z, l₃⟩
    · simp at hy
    · exact hl y (by rwa [List.getLast?_cons_cons, List.getLast?_cons_cons])

private theorem eraseForks_inj (n : ℕ) : ∀ (l₁ l₂ : List (ForkedVertex A m)), l₁.length ≤ n →
    ∀ u : ReadVertex A m, (ForkedVertex.base u :: l₁).IsChain (forkedGraph A m).Adj →
    (ForkedVertex.base u :: l₂).IsChain (forkedGraph A m).Adj →
    (∀ y ∈ l₁.getLast?, ∃ v, y = .base v) → (∀ y ∈ l₂.getLast?, ∃ v, y = .base v) →
    eraseForks l₁ = eraseForks l₂ → l₁ = l₂ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l₁ l₂ hn u hc₁ hc₂ hl₁ hl₂ he
  have tail : ∀ (a : ForkedVertex A m) (l : List (ForkedVertex A m)),
      (∀ y ∈ (a :: l).getLast?, ∃ v, y = .base v) → ∀ y ∈ l.getLast?, ∃ v, y = .base v := by
    intro a l h y hy
    rcases l with _ | ⟨z, l⟩
    · simp at hy
    · exact h y (by rwa [List.getLast?_cons_cons])
  match l₁, l₂, hc₁, hc₂, hl₁, hl₂, he with
  | [], [], _, _, _, _, _ => rfl
  | [], b :: l₂', _, _, _, hl₂, he =>
    exact absurd he.symm (eraseForks_ne_nil (List.cons_ne_nil _ _) hl₂)
  | b :: l₁', [], _, _, hl₁, _, he =>
    exact absurd he (eraseForks_ne_nil (List.cons_ne_nil _ _) hl₁)
  | .base v₁ :: l₁', .base v₂ :: l₂', hc₁, hc₂, hl₁, hl₂, he =>
    rw [eraseForks_cons_base, eraseForks_cons_base, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rw [List.isChain_cons_cons] at hc₁ hc₂
    rw [ih l₁'.length (by simp at hn; omega) l₁' l₂' le_rfl v₁ hc₁.2 hc₂.2 (tail _ _ hl₁)
      (tail _ _ hl₂) he]
  | .base v₁ :: l₁', .fork i w hw :: [], _, _, _, hl₂, _ => simp at hl₂
  | .base v₁ :: l₁', .fork i w hw :: y :: l₂', hc₁, hc₂, _, _, he =>
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc₂
    obtain ⟨v₂, rfl, -⟩ := forkedGraph_adj_fork_iff.1 hc₂.2.1
    rw [eraseForks_cons_base, eraseForks_cons_fork, eraseForks_cons_base, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact (not_adj_base_of_fork (List.isChain_cons_cons.1 hc₁).1 hc₂.1 hc₂.2.1).elim
  | .fork i w hw :: [], _, _, _, hl₁, _, _ => simp at hl₁
  | .fork i w hw :: y :: l₁', .base v₂ :: l₂', hc₁, hc₂, _, _, he =>
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc₁
    obtain ⟨v₁, rfl, -⟩ := forkedGraph_adj_fork_iff.1 hc₁.2.1
    rw [eraseForks_cons_base, eraseForks_cons_fork, eraseForks_cons_base, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact (not_adj_base_of_fork (List.isChain_cons_cons.1 hc₂).1 hc₁.1 hc₁.2.1).elim
  | .fork i w hw :: y :: l₁', .fork i' w' hw' :: [], _, _, _, hl₂, _ => simp at hl₂
  | .fork i w hw :: y₁ :: l₁', .fork i' w' hw' :: y₂ :: l₂', hc₁, hc₂, hl₁, hl₂, he =>
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc₁ hc₂
    have hf := fork_eq_of_adj hc₁.1 hc₂.1
    obtain ⟨v₁, rfl, -⟩ := forkedGraph_adj_fork_iff.1 hc₁.2.1
    obtain ⟨v₂, rfl, -⟩ := forkedGraph_adj_fork_iff.1 hc₂.2.1
    rw [eraseForks_cons_fork, eraseForks_cons_fork, eraseForks_cons_base,
      eraseForks_cons_base, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rw [hf, ih l₁'.length (by simp at hn; omega) l₁' l₂' le_rfl v₁ hc₁.2.2 hc₂.2.2
      (tail _ _ (tail _ _ hl₁)) (tail _ _ (tail _ _ hl₂)) he]

private theorem exists_lift : ∀ (q : List (ReadVertex A m)) (u : ReadVertex A m),
    (u :: q).IsChain (readGraph A m).Adj → ∃ l : List (ForkedVertex A m),
      (ForkedVertex.base u :: l).IsChain (forkedGraph A m).Adj ∧ eraseForks l = q ∧
      (ForkedVertex.base u :: l).getLast? = (u :: q).getLast?.map .base := by
  intro q
  induction q with
  | nil => intro u _; exact ⟨[], List.isChain_singleton _, rfl, rfl⟩
  | cons v q ih =>
    intro u hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨l, hl, he, hlast⟩ := ih v hc.2
    have hbase : (forkedGraph A m).Adj (.base u) (.base v) →
        ∃ l : List (ForkedVertex A m),
          (ForkedVertex.base u :: l).IsChain (forkedGraph A m).Adj ∧ eraseForks l = v :: q ∧
          (ForkedVertex.base u :: l).getLast? = (u :: v :: q).getLast?.map .base := by
      intro huv
      refine ⟨.base v :: l, List.isChain_cons_cons.2 ⟨huv, hl⟩, by rw [eraseForks_cons_base, he],
        ?_⟩
      rw [List.getLast?_cons_cons, hlast, List.getLast?_cons_cons]
    rcases u with _ | _ | ⟨a, r, hr⟩
    · exact hbase ⟨hc.1, Or.inl rfl⟩
    · rcases v with _ | _ | _ <;> simp [readGraph] at hc
    · rcases v with _ | _ | ⟨b, r', hr'⟩
      · simp [readGraph] at hc
      · exact hbase ⟨hc.1, Or.inr rfl⟩
      · have h1 := hc.1
        rw [readGraph_adj_read_read] at h1
        have hw : r.drop (r.length - overlapLength A a) ∈ blockKeys A m a :=
          mem_blockKeys.2 ⟨by omega, r, r', hc.1.2, rfl⟩
        refine ⟨.fork a _ hw :: .base (.read b r' hr') :: l, ?_, ?_, ?_⟩
        · refine List.isChain_cons_cons.2 ⟨⟨rfl, (mem_block_left rfl).2 ⟨h1.2.1, rfl⟩⟩,
            List.isChain_cons_cons.2 ⟨⟨by simp [ReadVertex.amplicon, h1.1],
              (mem_block_right h1.1).2 ⟨h1.2.2.1, h1.2.2.2.symm⟩⟩, hl⟩⟩
        · rw [eraseForks_cons_fork, eraseForks_cons_base, he]
        · rw [List.getLast?_cons_cons, List.getLast?_cons_cons, hlast, List.getLast?_cons_cons]

/-- **The forked graph has the same source–sink paths.** Deleting the fork vertices
(`eraseForks`) maps the paths of `forkedGraph A m` from `base source` to `base sink` bijectively
onto the paths of `readGraph A m` from the source to the sink.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (as for
`G`, every full-size quasispecies corresponds to an `(s, t)`-path in `H`). -/
theorem bijOn_eraseForks :
    Set.BijOn eraseForks
      {p | (forkedGraph A m).IsPathBetween (.base .source) (.base .sink) p}
      {q | (readGraph A m).IsPathBetween .source .sink q} := by
  have lastb : ∀ (l : List (ForkedVertex A m)),
      (ForkedVertex.base .source :: l).getLast? = some (.base .sink) →
      ∀ y ∈ l.getLast?, ∃ v, y = .base v := by
    intro l h y hy
    rcases l with _ | ⟨z, l⟩
    · simp at hy
    · rw [List.getLast?_cons_cons, hy] at h
      exact ⟨_, Option.some.inj h⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨⟨hc, hh, hl⟩, -⟩
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 hh
    have hc' := isChain_eraseForks l.length l le_rfl _ hc (lastb l hl)
    exact ⟨⟨hc', rfl, getLast?_eraseForks hl⟩, (readGraph_isAcyclic A m).nodup_of_isChain hc'⟩
  · rintro p₁ ⟨⟨hc₁, hh₁, hl₁⟩, -⟩ p₂ ⟨⟨hc₂, hh₂, hl₂⟩, -⟩ he
    obtain ⟨l₁, rfl⟩ := List.head?_eq_some_iff.1 hh₁
    obtain ⟨l₂, rfl⟩ := List.head?_eq_some_iff.1 hh₂
    rw [eraseForks_cons_base, eraseForks_cons_base, List.cons.injEq] at he
    rw [eraseForks_inj l₁.length l₁ l₂ le_rfl _ hc₁ hc₂ (lastb l₁ hl₁) (lastb l₂ hl₂) he.2]
  · rintro q ⟨⟨hc, hh, hl⟩, -⟩
    obtain ⟨q', rfl⟩ := List.head?_eq_some_iff.1 hh
    obtain ⟨l, hcl, he, hlast⟩ := exists_lift q' _ hc
    refine ⟨.base .source :: l, ⟨⟨hcl, rfl, by rw [hlast, hl]; rfl⟩,
      forkedGraph_isAcyclic.nodup_of_isChain hcl⟩, by rw [eraseForks_cons_base, he]⟩

end Paths

/-! ### Arc counts of a clique and its fork -/

section Counts

variable [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}

/-- **A fork has one incoming arc per read of the first amplicon.** The number of arcs into
`fork i w _` is the number `p` of reads of `A i` in `block A m i w`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Figure 1 (the edges `(u, v_fork)` for `u ∈ C ∩ A_i`). -/
theorem card_forkedGraph_into_fork (i : Fin m) (w : List α) (hw : w ∈ blockKeys A m i) :
    (Finset.univ.filter fun x => (forkedGraph A m).Adj x (.fork i w hw)).card =
      ((block A m i w).filter fun x => x.amplicon = some i.val).card := by
  have e : (Finset.univ.filter fun x => (forkedGraph A m).Adj x (.fork i w hw)) =
      ((block A m i w).filter fun x => x.amplicon = some i.val).map
        ⟨ForkedVertex.base, fun _ _ h => by cases h; rfl⟩ := by
    ext x
    rcases x with u | ⟨j, w', hw'⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h; exact ⟨u, ⟨h.2, h.1⟩, rfl⟩
      · rintro ⟨a, ⟨ha, ha'⟩, hau⟩
        cases hau
        exact ⟨ha', ha⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => False.elim h, by rintro ⟨_, _, h⟩; cases h⟩
  rw [e, Finset.card_map]

/-- **A fork has one outgoing arc per read of the second amplicon.** The number of arcs out of
`fork i w _` is the number `q` of reads of `A (i + 1)` in `block A m i w`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Figure 1 (the edges `(v_fork, v)` for `v ∈ C ∩ A_{i+1}`). -/
theorem card_forkedGraph_out_of_fork (i : Fin m) (w : List α) (hw : w ∈ blockKeys A m i) :
    (Finset.univ.filter fun y => (forkedGraph A m).Adj (.fork i w hw) y).card =
      ((block A m i w).filter fun y => y.amplicon = some (i.val + 1)).card := by
  have e : (Finset.univ.filter fun y => (forkedGraph A m).Adj (.fork i w hw) y) =
      ((block A m i w).filter fun y => y.amplicon = some (i.val + 1)).map
        ⟨ForkedVertex.base, fun _ _ h => by cases h; rfl⟩ := by
    ext y
    rcases y with v | ⟨j, w', hw'⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h; exact ⟨v, ⟨h.2, h.1⟩, rfl⟩
      · rintro ⟨a, ⟨ha, ha'⟩, hau⟩
        cases hau
        exact ⟨ha', ha⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => False.elim h, by rintro ⟨_, _, h⟩; cases h⟩
  rw [e, Finset.card_map]

/-- **A clique has `p q` arcs.** The number of arcs of the read graph between two vertices of
`block A m i w` is `p * q`, for the numbers `p` of reads of `A i` and `q` of reads of `A (i + 1)`
in the block.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (for
every bipartite clique `K_{p,q}`, `p q` edges in `G` are replaced by `p + q` edges in `H`). -/
theorem card_readGraph_adj_block (i : ℕ) (w : List α) :
    ((block A m i w ×ˢ block A m i w).filter fun e => (readGraph A m).Adj e.1 e.2).card =
      ((block A m i w).filter fun x => x.amplicon = some i).card *
        ((block A m i w).filter fun y => y.amplicon = some (i + 1)).card := by
  rw [← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    have hx' := amplicon_of_mem_block hx
    have hy' := amplicon_of_mem_block hy
    rcases x with _ | _ | ⟨a, r, hr⟩
    · simp [ReadVertex.amplicon] at hx'
    · simp [ReadVertex.amplicon] at hx'
    rcases y with _ | _ | ⟨b, r', hr'⟩
    · simp [ReadVertex.amplicon] at hy'
    · simp [ReadVertex.amplicon] at hy'
    rw [readGraph_adj_read_read] at hxy
    simp only [ReadVertex.amplicon, Option.some.injEq] at hx' hy' ⊢
    exact ⟨⟨hx, by omega⟩, hy, by omega⟩
  · rintro ⟨⟨hx, hxi⟩, hy, hyi⟩
    exact ⟨⟨hx, hy⟩, readGraph_adj_of_mem_block hx hy hxi hyi⟩

end Counts

section ListLemmas

variable {β γ : Type*}

private theorem pair_infix_cons {a b x : β} {l : List β} :
    [a, b] <:+: x :: l ↔ (x = a ∧ l.head? = some b) ∨ [a, b] <:+: l := by
  rw [List.infix_cons_iff]
  rcases l with _ | ⟨y, l⟩
  · simp
  · simp [eq_comm]

private theorem mem_of_pair_infix_left {a b : β} {l : List β} (h : [a, b] <:+: l) : a ∈ l :=
  h.subset (by simp)

private theorem mem_of_pair_infix_right {a b : β} {l : List β} (h : [a, b] <:+: l) : b ∈ l :=
  h.subset (by simp)

private theorem eq_of_pair_infix_of_nodup_right {a b b' : β} : ∀ {l : List β}, l.Nodup →
    [a, b] <:+: l → [a, b'] <:+: l → b = b'
  | [], _, h, _ => by simp at h
  | x :: l, hl, h, h' => by
    rw [List.nodup_cons] at hl
    rw [pair_infix_cons] at h h'
    rcases h with ⟨rfl, hb⟩ | h <;> rcases h' with ⟨hx, hb'⟩ | h'
    · exact Option.some.inj (hb.symm.trans hb')
    · exact absurd (mem_of_pair_infix_left h') hl.1
    · subst hx; exact absurd (mem_of_pair_infix_left h) hl.1
    · exact eq_of_pair_infix_of_nodup_right hl.2 h h'

private theorem eq_of_pair_infix_of_nodup_left {a a' b : β} : ∀ {l : List β}, l.Nodup →
    [a, b] <:+: l → [a', b] <:+: l → a = a'
  | [], _, h, _ => by simp at h
  | x :: l, hl, h, h' => by
    rw [List.nodup_cons] at hl
    have head_not : ∀ {c : β}, l.head? = some b → ¬ [c, b] <:+: l := by
      intro c hb hc
      obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.1 hb
      rw [List.nodup_cons] at hl
      rw [pair_infix_cons] at hc
      rcases hc with ⟨-, hc⟩ | hc
      · exact hl.2.1 (List.mem_of_mem_head? hc)
      · exact hl.2.1 (mem_of_pair_infix_right hc)
    rw [pair_infix_cons] at h h'
    rcases h with ⟨rfl, hb⟩ | h <;> rcases h' with ⟨hx, hb'⟩ | h'
    · exact hx
    · exact absurd h' (head_not hb)
    · exact absurd h (head_not hb')
    · exact eq_of_pair_infix_of_nodup_left hl.2 h h'

private theorem exists_pair_infix_left {v : β} : ∀ {l : List β}, v ∈ l → l.head? ≠ some v →
    ∃ a, [a, v] <:+: l
  | [], h, _ => by simp at h
  | x :: l, h, hne => by
    rcases List.mem_cons.1 h with rfl | h
    · simp at hne
    · rcases l with _ | ⟨y, l⟩
      · simp at h
      · by_cases hy : y = v
        · subst hy; exact ⟨x, ⟨[], l, by simp⟩⟩
        · obtain ⟨a, ha⟩ := exists_pair_infix_left h (by simpa using hy)
          exact ⟨a, ha.trans (List.infix_cons (List.infix_refl _))⟩

private theorem exists_pair_infix_right {v : β} : ∀ {l : List β}, v ∈ l → l.getLast? ≠ some v →
    ∃ b, [v, b] <:+: l
  | [], h, _ => by simp at h
  | x :: l, h, hne => by
    rcases l with _ | ⟨y, l⟩
    · simp_all
    · by_cases hx : x = v
      · subst hx; exact ⟨y, ⟨[], l, by simp⟩⟩
      · have h' : v ∈ y :: l := by
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hx
          · exact h
        obtain ⟨b, hb⟩ := exists_pair_infix_right h' (by rwa [List.getLast?_cons_cons] at hne)
        exact ⟨b, hb.trans (List.infix_cons (List.infix_refl _))⟩

private theorem rel_of_pair_infix {R : β → β → Prop} {a b : β} {l : List β} (hl : l.IsChain R)
    (h : [a, b] <:+: l) : R a b :=
  List.isChain_pair.1 (hl.infix h)

private theorem eq_of_isChain_of_functional {R : β → β → Prop} (hR : ∀ a b c, R a b → R a c → b = c)
    {t : β} (ht : ∀ b, ¬ R t b) : ∀ (p q : List β) (a : β), (a :: p).IsChain R →
    (a :: q).IsChain R → (a :: p).getLast? = some t → (a :: q).getLast? = some t → p = q
  | [], [], _, _, _, _, _ => rfl
  | [], b :: q, a, _, hq, hp, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hp
    subst hp; exact (ht b (List.isChain_cons_cons.1 hq).1).elim
  | b :: p, [], a, hp, _, _, hq => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hq
    subst hq; exact (ht b (List.isChain_cons_cons.1 hp).1).elim
  | b :: p, c :: q, a, hp, hq, hlp, hlq => by
    rw [List.isChain_cons_cons] at hp hq
    obtain rfl := hR a b c hp.1 hq.1
    rw [List.getLast?_cons_cons] at hlp hlq
    rw [eq_of_isChain_of_functional hR ht p q b hp.2 hq.2 hlp hlq]

private theorem eq_of_pair_infix_of_consecutive {F : β → β → γ} : ∀ (rest : List β) (x₀ x₁ : β),
    (∀ a b c, [a, b, c] <:+: x₀ :: x₁ :: rest → F a b = F b c) →
    ∀ a b, [a, b] <:+: x₀ :: x₁ :: rest → F a b = F x₀ x₁
  | [], x₀, x₁, _, a, b, h => by
    have := List.IsInfix.eq_of_length h (by simp)
    simp only [List.cons.injEq, and_true] at this
    rw [this.1, this.2]
  | x₂ :: rest, x₀, x₁, hF, a, b, h => by
    rw [pair_infix_cons] at h
    rcases h with ⟨rfl, hb⟩ | h
    · simp only [List.head?_cons, Option.some.injEq] at hb; rw [hb]
    · rw [eq_of_pair_infix_of_consecutive rest x₁ x₂
        (fun a b c h => hF a b c (h.trans (List.infix_cons (List.infix_refl _)))) a b h]
      exact (hF x₀ x₁ x₂ ⟨[], rest, by simp⟩).symm

end ListLemmas

/-! ### The covering program -/

section Covering

variable {V : Type*} [Fintype V] (H : Digraph V) [DecidableRel H.Adj]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Arcs of a digraph.** The pairs `(u, v)` of vertices of `H` joined by an arc `u → v`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the
edge set `E(H)` carrying the variables of the program). -/
abbrev Arc : Type _ := {e : V × V // H.Adj e.1 e.2}

/-- **Inflow.** The sum of `x` over the arcs `u → v` into `v`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (3) (`∑_{(u,v) ∈ E(H)} g^i_{uv}`). -/
def inflow (x : Arc H → 𝕜) (v : V) : 𝕜 :=
  ∑ u, if h : H.Adj u v then x ⟨(u, v), h⟩ else 0

/-- **Outflow.** The sum of `x` over the arcs `v → w` out of `v`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (3) and (4) (`∑_{(v,w) ∈ E(H)} g^i_{vw}`). -/
def outflow (x : Arc H → 𝕜) (v : V) : 𝕜 :=
  ∑ w, if h : H.Adj v w then x ⟨(v, w), h⟩ else 0

/-- **Feasible solution of the covering program.** Flows `g i` and indicators `f i`, `i : Fin k`,
on the arcs of `H` satisfy the constraints of the program: every arc `e` gets total flow
`∑ i, g i e` at least its demand `d e` (2); each flow `g i` is conserved at every vertex other
than `s` and `t` (3); the indicators of each commodity add up to at most `1` over the arcs out of
every vertex (4); `g i e ≤ f i e` (5); `f i e ∈ {0, 1}` (6); and `g i e ∈ [0, 1]` (7).

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (2)–(7). -/
def IsCovering (s t : V) (d : V → V → 𝕜) (k : ℕ) (g f : Fin k → Arc H → 𝕜) : Prop :=
  (∀ e : Arc H, d e.1.1 e.1.2 ≤ ∑ i, g i e) ∧
    (∀ i v, v ≠ s → v ≠ t → inflow H (g i) v = outflow H (g i) v) ∧
    (∀ i v, outflow H (f i) v ≤ 1) ∧
    (∀ i e, g i e ≤ f i e) ∧
    (∀ i e, f i e = 0 ∨ f i e = 1) ∧
    (∀ i e, 0 ≤ g i e ∧ g i e ≤ 1)

/-- **Deciding feasibility.** `IsCovering H s t d k g f` is decidable.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (2)–(7). -/
instance [DecidableEq V] (s t : V) (d : V → V → 𝕜) (k : ℕ) (g f : Fin k → Arc H → 𝕜) :
    Decidable (IsCovering H s t d k g f) := by
  unfold IsCovering; infer_instance

/-- **Objective of the covering program.** The total flow out of `s`,
`∑ i, ∑_{(s,u)} g i (s, u)`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (1). -/
def coverCost (s : V) {k : ℕ} (g : Fin k → Arc H → 𝕜) : 𝕜 :=
  ∑ i, outflow H (g i) s

/-- **Optimal solution of the covering program.** `(g, f)` is feasible and no feasible solution
`(g', f')` with the same `k` has a smaller objective.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (1)–(7). -/
def IsOptimalCovering (s t : V) (d : V → V → 𝕜) (k : ℕ) (g f : Fin k → Arc H → 𝕜) : Prop :=
  IsCovering H s t d k g f ∧
    ∀ g' f', IsCovering H s t d k g' f' → coverCost H s g ≤ coverCost H s g'

/-- **Estimated variant frequency.** The flow of commodity `i` out of `s` divided by the total
flow of all commodities out of `s` (so `0` when that total is `0`).

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (9). -/
def variantFrequency (s : V) {k : ℕ} (g : Fin k → Arc H → 𝕜) (i : Fin k) : 𝕜 :=
  outflow H (g i) s / coverCost H s g

/-- **Flow along a vertex list.** `pathFlow H P c` takes the value `c` on every arc `u → v` with
`u` immediately followed by `v` in `P`, and `0` on the other arcs.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Problem 1 (a path `P_i` with frequency `g_i`). -/
def pathFlow [DecidableEq V] (P : List V) (c : 𝕜) : Arc H → 𝕜 :=
  fun e => if [e.1.1, e.1.2] <:+: P then c else 0

variable {H}

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem outflow_pathFlow_eq [DecidableEq V] {P : List V} {c : 𝕜} (hP : P.Nodup)
    (hc : P.IsChain H.Adj) {v b : V} (hb : [v, b] <:+: P) :
    outflow H (pathFlow H P c) v = c := by
  unfold outflow pathFlow
  rw [Finset.sum_eq_single b]
  · simp [rel_of_pair_infix hc hb, hb]
  · intro w _ hw
    split_ifs with h h'
    · exact absurd (eq_of_pair_infix_of_nodup_right hP h' hb) hw
    · rfl
    · rfl
  · simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem inflow_pathFlow_eq [DecidableEq V] {P : List V} {c : 𝕜} (hP : P.Nodup)
    (hc : P.IsChain H.Adj) {a v : V} (ha : [a, v] <:+: P) :
    inflow H (pathFlow H P c) v = c := by
  unfold inflow pathFlow
  rw [Finset.sum_eq_single a]
  · simp [rel_of_pair_infix hc ha, ha]
  · intro u _ hu
    split_ifs with h h'
    · exact absurd (eq_of_pair_infix_of_nodup_left hP h' ha) hu
    · rfl
    · rfl
  · simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem outflow_pathFlow_of_forall [DecidableEq V] {P : List V} {c : 𝕜} {v : V}
    (hv : ∀ b, ¬ [v, b] <:+: P) : outflow H (pathFlow H P c) v = 0 := by
  unfold outflow pathFlow
  exact Finset.sum_eq_zero fun w _ => by
    split_ifs with h h' <;> first | rfl | exact absurd h' (hv w)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem inflow_pathFlow_of_forall [DecidableEq V] {P : List V} {c : 𝕜} {v : V}
    (hv : ∀ a, ¬ [a, v] <:+: P) : inflow H (pathFlow H P c) v = 0 := by
  unfold inflow pathFlow
  exact Finset.sum_eq_zero fun w _ => by
    split_ifs with h h' <;> first | rfl | exact absurd h' (hv w)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- **A path flow leaves the source with its value.** For a path `P` of `H` from `s` to `t` with
`s ≠ t`, the outflow of `pathFlow H P c` at `s` is `c`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (1) and (9) (the flow out of `s` is the value of the path). -/
theorem outflow_pathFlow_source [DecidableEq V] {s t : V} {P : List V} {c : 𝕜}
    (hP : H.IsPathBetween s t P) (hst : s ≠ t) : outflow H (pathFlow H P c) s = c := by
  obtain ⟨⟨hc, hh, hl⟩, hn⟩ := hP
  obtain ⟨b, hb⟩ := exists_pair_infix_right (List.mem_of_mem_head? hh)
    (by rw [hl]; exact fun h => hst (Option.some.inj h).symm)
  exact outflow_pathFlow_eq hn hc hb

/-- **Weighted paths solve the covering program.** For paths `P i` of `H` from `s` to `t` and
weights `c i ∈ [0, 1]`, `i : Fin k`, such that every arc `e` gets total weight
`∑ i, pathFlow H (P i) (c i) e` at least its demand `d e`, the path flows
`pathFlow H (P i) (c i)` with the indicators `pathFlow H (P i) 1` are a feasible solution.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Problem 1 and Equations (2)–(7). -/
theorem isCovering_pathFlow [DecidableEq V] {s t : V} {d : V → V → 𝕜} {k : ℕ}
    (P : Fin k → List V) (c : Fin k → 𝕜) (hP : ∀ i, H.IsPathBetween s t (P i))
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hd : ∀ e : Arc H, d e.1.1 e.1.2 ≤ ∑ i, pathFlow H (P i) (c i) e) :
    IsCovering H s t d k (fun i => pathFlow H (P i) (c i)) (fun i => pathFlow H (P i) 1) := by
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hvs hvt
    obtain ⟨⟨hch, hh, hl⟩, hn⟩ := hP i
    by_cases hv : v ∈ P i
    · obtain ⟨a, ha⟩ := exists_pair_infix_left hv
        (by rw [hh]; exact fun h => hvs (Option.some.inj h).symm)
      obtain ⟨b, hb⟩ := exists_pair_infix_right hv
        (by rw [hl]; exact fun h => hvt (Option.some.inj h).symm)
      rw [inflow_pathFlow_eq hn hch ha, outflow_pathFlow_eq hn hch hb]
    · rw [inflow_pathFlow_of_forall fun a ha => hv (mem_of_pair_infix_right ha),
        outflow_pathFlow_of_forall fun b hb => hv (mem_of_pair_infix_left hb)]
  · intro i v
    obtain ⟨⟨hch, -, -⟩, hn⟩ := hP i
    by_cases hv : ∃ b, [v, b] <:+: P i
    · obtain ⟨b, hb⟩ := hv
      rw [outflow_pathFlow_eq hn hch hb]
    · rw [outflow_pathFlow_of_forall fun b hb => hv ⟨b, hb⟩]; exact zero_le_one
  · intro i e
    dsimp only [pathFlow]
    split_ifs
    · exact (hc i).2
    · rfl
  · intro i e
    dsimp only [pathFlow]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i e
    dsimp only [pathFlow]
    split_ifs
    · exact hc i
    · exact ⟨le_rfl, zero_le_one⟩

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- **The cost of weighted paths is their total weight.** For paths `P i` of `H` from `s` to `t`
with `s ≠ t`, the objective of the path flows `pathFlow H (P i) (c i)` is `∑ i, c i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Problem 1 and Equation (1) (the total frequency of the paths). -/
theorem coverCost_pathFlow [DecidableEq V] {s t : V} {k : ℕ} (hst : s ≠ t) (P : Fin k → List V)
    (c : Fin k → 𝕜) (hP : ∀ i, H.IsPathBetween s t (P i)) :
    coverCost H s (fun i => pathFlow H (P i) (c i)) = ∑ i, c i :=
  Finset.sum_congr rfl fun i _ => outflow_pathFlow_source (hP i) hst

end Covering

/-! ### Unsplittable commodities -/

section Unsplittable

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Digraph V} [DecidableRel H.Adj]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **One commodity is a single path flow.** Let `H` be a finite acyclic digraph with no arc into
`s` and no arc out of `t`. A flow `x` that is conserved at every vertex other than `s` and `t`,
has values in `[0, 1]`, and lies below indicators `y` with values in `{0, 1}` whose sum over the
arcs out of every vertex is at most `1`, is either `0` or the flow `pathFlow H P c` of a path `P`
of `H` from `s` to `t` with a value `0 < c ≤ 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (3)–(8) (the constraints (4) make each flow unsplittable, along a simple `(s, t)`-path,
with equal values on its edges). -/
theorem eq_zero_or_eq_pathFlow_of_flow {s t : V} (hH : H.IsAcyclic) (hs : ∀ v, ¬ H.Adj v s)
    (ht : ∀ v, ¬ H.Adj t v) (x y : Arc H → 𝕜)
    (hcons : ∀ v, v ≠ s → v ≠ t → inflow H x v = outflow H x v)
    (hout : ∀ v, outflow H y v ≤ 1) (hle : ∀ e, x e ≤ y e) (hbin : ∀ e, y e = 0 ∨ y e = 1)
    (hI : ∀ e, 0 ≤ x e ∧ x e ≤ 1) :
    x = 0 ∨ ∃ P c, H.IsPathBetween s t P ∧ 0 < c ∧ c ≤ 1 ∧ x = pathFlow H P c := by
  let val : V → V → 𝕜 := fun u v => if h : H.Adj u v then x ⟨(u, v), h⟩ else 0
  have hval0 : ∀ u v, 0 ≤ val u v := fun u v => by
    simp only [val]; split_ifs
    · exact (hI _).1
    · exact le_rfl
  have hval : ∀ u v (h : H.Adj u v), val u v = x ⟨(u, v), h⟩ := fun u v h => by simp [val, h]
  let S : Digraph V := ⟨fun u v => ∃ h : H.Adj u v, 0 < x ⟨(u, v), h⟩⟩
  have hSpos : ∀ u v, 0 < val u v → S.Adj u v := fun u v hp => by
    by_cases h : H.Adj u v
    · exact ⟨h, by rwa [hval u v h] at hp⟩
    · simp [val, h] at hp
  have hSval : ∀ u v, S.Adj u v → 0 < val u v := fun u v ⟨h, hp⟩ => by rwa [hval u v h]
  have hSH : ∀ u v, S.Adj u v → H.Adj u v := fun u v ⟨h, _⟩ => h
  have hy1 : ∀ e, 0 < x e → y e = 1 := fun e hp => (hbin e).resolve_left fun h0 => by
    have := hle e; rw [h0] at this; exact absurd hp (not_lt.2 this)
  have hfun : ∀ a b c, S.Adj a b → S.Adj a c → b = c := by
    rintro a b c ⟨hb, pb⟩ ⟨hc, pc⟩
    by_contra hne
    have hy0 : ∀ w, 0 ≤ (if h : H.Adj a w then y ⟨(a, w), h⟩ else 0) := fun w => by
      split_ifs
      · rcases hbin ⟨(a, w), _⟩ with h | h <;> rw [h]
        exact zero_le_one
      · exact le_rfl
    have h2 : (∑ w ∈ ({b, c} : Finset V), if h : H.Adj a w then y ⟨(a, w), h⟩ else 0) ≤
        outflow H y a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => hy0 w
    rw [Finset.sum_pair hne] at h2
    simp only [hb, hc, ↓reduceDIte, hy1 _ pb, hy1 _ pc] at h2
    have := hout a
    linarith
  have pos_sum : ∀ F : V → 𝕜, 0 < ∑ w, F w → ∃ w, 0 < F w := by
    intro F hpos
    by_contra hn
    exact absurd hpos (not_lt.2 (Finset.sum_nonpos fun w _ => not_lt.1 fun h => hn ⟨w, h⟩))
  have term_le : ∀ (F : V → 𝕜), (∀ w, 0 ≤ F w) → ∀ w, F w ≤ ∑ w, F w :=
    fun F hF w => Finset.single_le_sum (fun w _ => hF w) (Finset.mem_univ w)
  obtain ⟨σ, hσ⟩ := hH.exists_isTopologicalOrder
  have back : ∀ n, ∀ u, (σ u : ℕ) = n → ∀ v, S.Adj u v → Relation.ReflTransGen S.Adj s u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro u hu v huv
    by_cases hus : u = s
    · rw [hus]
    · have hut : u ≠ t := fun e => ht v (e ▸ hSH u v huv)
      have hin : 0 < ∑ w, val w u := by
        change 0 < inflow H x u
        rw [hcons u hus hut]
        exact lt_of_lt_of_le (hSval u v huv) (term_le _ (fun w => hval0 u w) v)
      obtain ⟨w, hw⟩ := pos_sum _ hin
      have hwu := hSpos w u hw
      have hlt : (σ w : ℕ) < n := by rw [← hu]; exact hσ (hSH w u hwu)
      exact (ih _ hlt w rfl u hwu).tail hwu
  have fwd : ∀ n, ∀ v, Fintype.card V - (σ v : ℕ) = n → ∀ u, S.Adj u v →
      Relation.ReflTransGen S.Adj v t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro v hv u huv
    by_cases hvt : v = t
    · rw [hvt]
    · have hvs : v ≠ s := fun e => hs u (e ▸ hSH u v huv)
      have hpos : 0 < ∑ w, val v w := by
        change 0 < outflow H x v
        rw [← hcons v hvs hvt]
        exact lt_of_lt_of_le (hSval u v huv) (term_le _ (fun w => hval0 w v) u)
      obtain ⟨w, hw⟩ := pos_sum _ hpos
      have hvw := hSpos v w hw
      have hlt : (σ v : ℕ) < σ w := hσ (hSH v w hvw)
      have hlt' : Fintype.card V - (σ w : ℕ) < n := by have := (σ w).isLt; omega
      exact Relation.ReflTransGen.head hvw (ih _ hlt' w rfl v hvw)
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  obtain ⟨e, he⟩ : ∃ e, x e ≠ 0 := by
    by_contra hn
    exact hx0 (funext fun e => not_not.1 fun h => hn ⟨e, h⟩)
  have hepos : 0 < x e := lt_of_le_of_ne (hI e).1 (Ne.symm he)
  obtain ⟨⟨u₀, v₀⟩, h₀⟩ := e
  have hS₀ : S.Adj u₀ v₀ := ⟨h₀, hepos⟩
  have walk : ∀ u v, S.Adj u v → ∃ P, S.IsWalkBetween s t P ∧ [u, v] <:+: P := by
    intro u v huv
    obtain ⟨W₁, hW₁⟩ :=
      (Digraph.reflTransGen_iff_exists_isWalkBetween (G := S)).1 (back _ u rfl v huv)
    obtain ⟨W₂, hW₂⟩ :=
      (Digraph.reflTransGen_iff_exists_isWalkBetween (G := S)).1 (fwd _ v rfl u huv)
    obtain ⟨W₁', rfl⟩ := List.getLast?_eq_some_iff.1 hW₁.2.2
    obtain ⟨W₂', rfl⟩ := List.head?_eq_some_iff.1 hW₂.2.1
    refine ⟨W₁' ++ [u] ++ v :: W₂', ⟨?_, ?_, ?_⟩, ⟨W₁', W₂', by simp⟩⟩
    · rw [List.isChain_append]
      exact ⟨hW₁.1, hW₂.1, by simp [huv]⟩
    · have := hW₁.2.1
      rw [List.head?_append] at this
      rw [List.head?_append, List.head?_append]
      cases W₁' <;> simp_all
    · have := hW₂.2.2
      rw [List.getLast?_append, this]
      rfl
  obtain ⟨P, hPw, hP₀⟩ := walk u₀ v₀ hS₀
  have hPH : P.IsChain H.Adj := hPw.1.imp fun a b h => hSH a b h
  have hPn : P.Nodup := hH.nodup_of_isChain hPH
  have huniq : ∀ Q, S.IsWalkBetween s t Q → Q = P := by
    intro Q hQ
    obtain ⟨Q', rfl⟩ := List.head?_eq_some_iff.1 hQ.2.1
    obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hPw.2.1
    rw [eq_of_isChain_of_functional hfun (fun b hb => ht b (hSH t b hb)) Q' P' s hQ.1 hPw.1
      hQ.2.2 hPw.2.2]
  have honP : ∀ a b, S.Adj a b ↔ [a, b] <:+: P := by
    intro a b
    constructor
    · intro hab
      obtain ⟨Q, hQ, hab'⟩ := walk a b hab
      rwa [huniq Q hQ] at hab'
    · exact rel_of_pair_infix hPw.1
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.1 hPw.2.1
  rcases P' with _ | ⟨p₁, rest⟩
  · exact absurd (List.IsInfix.length_le hP₀) (by simp)
  have hsp : S.Adj s p₁ := (honP s p₁).2 ⟨[], rest, by simp⟩
  refine ⟨s :: p₁ :: rest, val s p₁, ⟨⟨hPH, rfl, hPw.2.2⟩, hPn⟩, hSval _ _ hsp, ?_, ?_⟩
  · obtain ⟨hh, _⟩ := hsp
    rw [hval _ _ hh]
    exact (hI _).2
  have hcons3 : ∀ a b c, [a, b, c] <:+: s :: p₁ :: rest → val a b = val b c := by
    intro a b c habc
    have hab : [a, b] <:+: s :: p₁ :: rest := List.IsInfix.trans ⟨[], [c], by simp⟩ habc
    have hbc : [b, c] <:+: s :: p₁ :: rest := List.IsInfix.trans ⟨[a], [], by simp⟩ habc
    have Sab := (honP a b).2 hab
    have Sbc := (honP b c).2 hbc
    have hbs : b ≠ s := fun e => hs a (e ▸ hSH a b Sab)
    have hbt : b ≠ t := fun e => ht c (e ▸ hSH b c Sbc)
    have hin : (∑ u, val u b) = val a b := by
      rw [Finset.sum_eq_single a]
      · intro u _ hu
        by_contra hne
        have := (honP u b).1 (hSpos u b (lt_of_le_of_ne (hval0 u b) (Ne.symm hne)))
        exact hu (eq_of_pair_infix_of_nodup_left hPn this hab)
      · simp
    have hout2 : (∑ w, val b w) = val b c := by
      rw [Finset.sum_eq_single c]
      · intro w _ hw
        by_contra hne
        have := (honP b w).1 (hSpos b w (lt_of_le_of_ne (hval0 b w) (Ne.symm hne)))
        exact hw (eq_of_pair_infix_of_nodup_right hPn this hbc)
      · simp
    have := hcons b hbs hbt
    change (∑ u, val u b) = ∑ w, val b w at this
    rw [← hin, this, hout2]
  funext e'
  obtain ⟨⟨a, b⟩, hab⟩ := e'
  simp only [pathFlow]
  split_ifs with hinf
  · rw [← hval a b hab]
    exact eq_of_pair_infix_of_consecutive rest s p₁ hcons3 a b hinf
  · have : ¬ 0 < x ⟨(a, b), hab⟩ := fun hp => hinf ((honP a b).1 ⟨hab, hp⟩)
    exact le_antisymm (not_lt.1 this) (hI _).1

/-- **The commodities of a feasible solution are unsplittable.** On a finite acyclic digraph `H`
with no arc into `s` and no arc out of `t`, every flow `g i` of a feasible solution of the
covering program is either `0` or the flow `pathFlow H P c` of a path `P` of `H` from `s` to `t`
with a value `0 < c ≤ 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (2)–(8) (each flow `g^i` is unsplittable, along a simple `(s, t)`-path `P_i`). -/
theorem IsCovering.eq_zero_or_eq_pathFlow {s t : V} {d : V → V → 𝕜} {k : ℕ}
    {g f : Fin k → Arc H → 𝕜} (h : IsCovering H s t d k g f) (hH : H.IsAcyclic)
    (hs : ∀ v, ¬ H.Adj v s) (ht : ∀ v, ¬ H.Adj t v) (i : Fin k) :
    g i = 0 ∨ ∃ P c, H.IsPathBetween s t P ∧ 0 < c ∧ c ≤ 1 ∧ g i = pathFlow H P c :=
  eq_zero_or_eq_pathFlow_of_flow hH hs ht (g i) (f i) (h.2.1 i) (h.2.2.1 i) (h.2.2.2.1 i)
    (h.2.2.2.2.1 i) (h.2.2.2.2.2 i)

end Unsplittable

/-! ### Costs and frequencies -/

section Frequencies

variable {V : Type*} [Fintype V] {H : Digraph V} [DecidableRel H.Adj]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **An arc carries at most the outflow of its tail.** For a nonnegative flow `x` and an arc
`e = (u, v)`, `x e ≤ outflow H x u`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (3) (the flow through a vertex). -/
theorem le_outflow (x : Arc H → 𝕜) (hx : ∀ e, 0 ≤ x e) (e : Arc H) :
    x e ≤ outflow H x e.1.1 := by
  obtain ⟨⟨u, v⟩, h⟩ := e
  have := Finset.single_le_sum (f := fun w => if h : H.Adj u w then x ⟨(u, w), h⟩ else 0)
    (fun w _ => by split_ifs; exacts [hx _, le_rfl]) (Finset.mem_univ v)
  simpa [h, outflow] using this

/-- **An arc carries at most the inflow of its head.** For a nonnegative flow `x` and an arc
`e = (u, v)`, `x e ≤ inflow H x v`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (3) (the flow through a vertex). -/
theorem le_inflow (x : Arc H → 𝕜) (hx : ∀ e, 0 ≤ x e) (e : Arc H) :
    x e ≤ inflow H x e.1.2 := by
  obtain ⟨⟨u, v⟩, h⟩ := e
  have := Finset.single_le_sum (f := fun w => if h : H.Adj w v then x ⟨(w, v), h⟩ else 0)
    (fun w _ => by split_ifs; exacts [hx _, le_rfl]) (Finset.mem_univ u)
  simpa [h, inflow] using this

/-- **Nonnegative flows have nonnegative outflow.** For a nonnegative flow `x`,
`0 ≤ outflow H x v`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (7) (`g^i_{uv} ∈ [0, 1]`). -/
theorem outflow_nonneg (x : Arc H → 𝕜) (hx : ∀ e, 0 ≤ x e) (v : V) : 0 ≤ outflow H x v :=
  Finset.sum_nonneg fun w _ => by split_ifs; exacts [hx _, le_rfl]

/-- **An optimum costs at most any weighted path cover.** If `(g, f)` is optimal and `s ≠ t`,
then for paths `P i` of `H` from `s` to `t` and weights `c i ∈ [0, 1]`, `i : Fin k`, whose path
flows give every arc `e` total weight at least `d e`, the objective of `g` is at most `∑ i, c i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Problem 1 and Equations (1)–(7) (the covering of minimal total frequency). -/
theorem IsOptimalCovering.coverCost_le [DecidableEq V] {s t : V} {d : V → V → 𝕜} {k : ℕ}
    {g f : Fin k → Arc H → 𝕜} (hopt : IsOptimalCovering H s t d k g f) (hst : s ≠ t)
    (P : Fin k → List V) (c : Fin k → 𝕜) (hP : ∀ i, H.IsPathBetween s t (P i))
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hd : ∀ e : Arc H, d e.1.1 e.1.2 ≤ ∑ i, pathFlow H (P i) (c i) e) :
    coverCost H s g ≤ ∑ i, c i := by
  have := hopt.2 _ _ (isCovering_pathFlow P c hP hc hd)
  rwa [coverCost_pathFlow hst P c hP] at this

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- **Estimated frequencies add up to one.** When the objective `coverCost H s g` is nonzero, the
frequencies `variantFrequency H s g i`, `i : Fin k`, add up to `1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (9). -/
theorem sum_variantFrequency (s : V) {k : ℕ} (g : Fin k → Arc H → 𝕜)
    (h : coverCost H s g ≠ 0) : ∑ i, variantFrequency H s g i = 1 := by
  unfold variantFrequency
  rw [← Finset.sum_div]
  exact div_self h

/-- **Estimated frequencies are nonnegative.** For nonnegative flows `g i`,
`0 ≤ variantFrequency H s g i`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (9). -/
theorem variantFrequency_nonneg (s : V) {k : ℕ} (g : Fin k → Arc H → 𝕜)
    (hg : ∀ i e, 0 ≤ g i e) (i : Fin k) : 0 ≤ variantFrequency H s g i :=
  div_nonneg (outflow_nonneg _ (hg i) s)
    (Finset.sum_nonneg fun j _ => outflow_nonneg _ (hg j) s)

/-- **Estimated frequencies are at most one.** For nonnegative flows `g i`,
`variantFrequency H s g i ≤ 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (9). -/
theorem variantFrequency_le_one (s : V) {k : ℕ} (g : Fin k → Arc H → 𝕜)
    (hg : ∀ i e, 0 ≤ g i e) (i : Fin k) : variantFrequency H s g i ≤ 1 := by
  have hC : 0 ≤ coverCost H s g := Finset.sum_nonneg fun j _ => outflow_nonneg _ (hg j) s
  unfold variantFrequency
  rcases hC.eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]
    exact Finset.single_le_sum (fun j _ => outflow_nonneg _ (hg j) s) (Finset.mem_univ i)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- **Frequencies of path flows.** For paths `P i` of `H` from `s` to `t` with `s ≠ t`, the
estimated frequency of the path flow `pathFlow H (P i) (c i)` is `c i / ∑ j, c j`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equation (9) (the frequency of quasispecies `i` as the normalized size of the `i`-th flow). -/
theorem variantFrequency_pathFlow [DecidableEq V] {s t : V} {k : ℕ} (hst : s ≠ t)
    (P : Fin k → List V) (c : Fin k → 𝕜) (hP : ∀ i, H.IsPathBetween s t (P i)) (i : Fin k) :
    variantFrequency H s (fun i => pathFlow H (P i) (c i)) i = c i / ∑ j, c j := by
  unfold variantFrequency
  rw [coverCost_pathFlow hst P c hP, outflow_pathFlow_source (hP i) hst]

end Frequencies

section ForkedCovering

variable [DecidableEq α] {A : ℕ → Amplicon α} {m : ℕ}
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Unsplittable commodities on the forked read graph.** Every flow `g i` of a feasible solution
of the covering program on `forkedGraph A m`, from `base source` to `base sink` with the demands
`forkedDemand A m`, is either `0` or the flow `pathFlow (forkedGraph A m) P c` of a path `P` from
`base source` to `base sink` with a value `0 < c ≤ 1`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Equations (2)–(8) (the constraints (4) guarantee that the flows `g^i` are unsplittable). -/
theorem IsCovering.forked_eq_zero_or_eq_pathFlow {k : ℕ}
    {g f : Fin k → Arc (forkedGraph A m) → 𝕜}
    (h : IsCovering (forkedGraph A m) (.base .source) (.base .sink) (forkedDemand A m) k g f)
    (i : Fin k) :
    g i = 0 ∨ ∃ P c, (forkedGraph A m).IsPathBetween (.base .source) (.base .sink) P ∧
      0 < c ∧ c ≤ 1 ∧ g i = pathFlow (forkedGraph A m) P c :=
  h.eq_zero_or_eq_pathFlow forkedGraph_isAcyclic not_forkedGraph_adj_source
    not_forkedGraph_adj_sink i

/-- **Feasible solutions cover the reads.** In a feasible solution of the covering program on
`forkedGraph A m` with the demands `forkedDemand A m`, if the read graph has an arc from the read
`r` of `A i` to the read `r'` of `A j`, then the outflows of `base (read i r _)` summed over the
commodities are at least `readFrequency (A i) r`, and the inflows of `base (read j r' _)` summed
over the commodities are at least `readFrequency (A j) r'`.

Source: Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm",
Problem 1 and Equation (2) (the paths cover every edge `(u, v)` with frequency at least
`d(uv)`). -/
theorem IsCovering.readFrequency_le {k : ℕ} {g f : Fin k → Arc (forkedGraph A m) → 𝕜}
    (h : IsCovering (forkedGraph A m) (.base .source) (.base .sink) (forkedDemand A m) k g f)
    {i j : Fin m} {r r' : List α} {hr : r ∈ (A i).reads} {hr' : r' ∈ (A j).reads}
    (hadj : (readGraph A m).Adj (.read i r hr) (.read j r' hr')) :
    (readFrequency (A i) r : 𝕜) ≤ ∑ l, outflow (forkedGraph A m) (g l) (.base (.read i r hr)) ∧
      (readFrequency (A j) r' : 𝕜) ≤
        ∑ l, inflow (forkedGraph A m) (g l) (.base (.read j r' hr')) := by
  have h1 := hadj
  rw [readGraph_adj_read_read] at h1
  have hw : r.drop (r.length - overlapLength A i) ∈ blockKeys A m i :=
    mem_blockKeys.2 ⟨by omega, r, r', hadj.2, rfl⟩
  have a₁ : (forkedGraph A m).Adj (.base (.read i r hr)) (.fork i _ hw) :=
    ⟨rfl, (mem_block_left rfl).2 ⟨h1.2.1, rfl⟩⟩
  have a₂ : (forkedGraph A m).Adj (.fork i _ hw) (.base (.read j r' hr')) :=
    ⟨by simp [ReadVertex.amplicon, h1.1], (mem_block_right h1.1).2 ⟨h1.2.2.1, h1.2.2.2.symm⟩⟩
  have hg : ∀ l e, 0 ≤ g l e := fun l e => (h.2.2.2.2.2 l e).1
  constructor
  · calc (readFrequency (A i) r : 𝕜) = forkedDemand A m (.base (.read i r hr)) (.fork i _ hw) :=
          rfl
      _ ≤ ∑ l, g l ⟨(_, _), a₁⟩ := h.1 ⟨(_, _), a₁⟩
      _ ≤ _ := Finset.sum_le_sum fun l _ => le_outflow (g l) (hg l) ⟨(_, _), a₁⟩
  · calc (readFrequency (A j) r' : 𝕜) =
          forkedDemand A m (.fork i _ hw) (.base (.read j r' hr')) := rfl
      _ ≤ ∑ l, g l ⟨(_, _), a₂⟩ := h.1 ⟨(_, _), a₂⟩
      _ ≤ _ := Finset.sum_le_sum fun l _ => le_inflow (g l) (hg l) ⟨(_, _), a₂⟩

end ForkedCovering

end Cslib.Bioinformatics.Assembly.ForkedReadGraph
