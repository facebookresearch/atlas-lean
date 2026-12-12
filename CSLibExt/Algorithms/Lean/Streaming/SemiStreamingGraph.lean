/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.SemiStreamingGraphModel
public import CSLibExt.Algorithms.Lean.Approximation.VertexCover
import Mathlib.Data.Fintype.Powerset

/-!
# Semi-streaming algorithms on graph streams

The space and error requirements are separate: a machine can have semi-streaming space without
solving its problem. `SolvesWithHighProbability` imposes both requirements on the same family.
The input modes, pass schedule, charged states and fresh-coin semantics are those of
`MathlibExt.Probability.Streaming.Graph`.

The example computes the **size**, not the edge list, of a greedy maximal matching. One bit per
vertex suffices to remember which vertices are matched. Its correctness is proved for the actual
bounded-state machine, by relating its final state to the matching-based vertex-cover scan.
-/

@[expose] public section

universe u

namespace MathlibExt.Probability.Streaming.Graph

open Cslib.Algorithms.Lean.TimeM

/-- **Semi-streaming graph model with insertion-only, dynamic and random-order edge streams.**
A family solves a graph problem with high probability in mode `mode` if, for a fixed positive
number of passes through the same stream in the same order, it uses at most
`C * n * log(n)^c * factor ε` bits of persistent state and has failure probability at most
`n^(-d)`. The constants and the sufficiently-large-`n` thresholds are independent of `n` and
`0 < ε < 1`; `C, d > 0`, `c` is a natural number and `factor` is positive on this interval.
Insertion-only inputs list each unordered edge exactly once in arbitrary order. Dynamic inputs
are signed updates to distinct-vertex pairs with each prefix multiplicity zero or one; the final
ones form the graph. In these modes error is bounded for every legal stream. In random order the
bound averages over uniform permutations of the edges independently of the fresh machine coins.

Sources: A. Bernstein, *Improved Bounds for Matching in Random-Order Streams*, ICALP 2020, §1
(orders, space and passes); Ahn, Guha and McGregor, *Graph Sketches: Sparsification, Spanners,
and Subgraphs*, PODS 2012, Definition 1 (signed multiplicities, here restricted to simple graphs);
A. McGregor, *Graph Stream Algorithms: A Survey*, SIGMOD Record 43(1), 2014, §1 (high probability).
-/
def SolvesWithHighProbability {p : ℕ} (mode : StreamModel) (A : AlgorithmFamily.{u} p)
    (factor : ℝ → ℝ) (ok : Correctness.{u}) : Prop :=
  HasSemiStreamingSpace A factor ∧ SucceedsWithHighProbability mode A ok

/-- `y` is the size of some maximal matching in `G`: the witness lists pairwise vertex-disjoint
edges of `G`, every edge of `G` meets a listed endpoint, and the length of the witness is `y`.
Thus the output can depend on the order, even on the same graph.

Sources: A. Bernstein, *Improved Bounds for Matching in Random-Order Streams*, ICALP 2020,
§1, pp. 12:1–12:2 (maximal matching under arbitrary edge order). -/
def IsMaximalMatchingSize {V : Type*} (G : SimpleGraph V) (y : ℝ) : Prop :=
  ∃ M : List (V × V), (∀ f ∈ M, G.Adj f.1 f.2) ∧ M.Pairwise VertexDisjoint ∧
    (∀ e ∈ G.edgeSet, ∃ f ∈ M, f.1 ∈ e ∨ f.2 ∈ e) ∧ y = M.length

-- Exactly 2^n sets of matched vertices; the code is used only to implement the bounded state.
local notation:max "coverCode[" V "]" =>
  (Fintype.equivFinOfCardEq (Fintype.card_finset (α := V)) : Finset V ≃ Fin (2 ^ Fintype.card V))

open Classical in
/-- **One-pass greedy maximal matching size.** The state encodes the set of matched vertices in
`n` bits. Initially it is empty. On an insertion whose two endpoints are both unmarked, mark
both; otherwise keep the state. The output is half the number of marked vertices. The machine
uses no coins or accuracy parameter. It ignores deletions and does not claim correctness on
dynamic streams. Its output is a cardinality, not a reconstruction of the selected edges.

Sources: A. Bernstein, *Improved Bounds for Matching in Random-Order Streams*, ICALP 2020,
§1, p. 12:2 (greedy maximal matching); the bit-set implementation for its size is derived here. -/
noncomputable def greedyMatchingSizeMachine (V : Type*) [Fintype V] :
    PassAlgorithm (Update V) 1 (Fintype.card V) 0 where
  init _ := coverCode[V] ∅
  step _ q a _ := match a with
    | some (e, true) =>
      let C := (coverCode[V]).symm q
      let uv := e.val.out
      if uv.1 ∈ C ∨ uv.2 ∈ C then q else coverCode[V] (insert uv.1 (insert uv.2 C))
    | _ => q
  out q := (((coverCode[V]).symm q).card : ℝ) / 2

/-- The one-pass greedy matching-size machines as a family: at every accuracy the state budget
is the number of vertices and the coin budget is zero.

Sources: A. Bernstein, *Improved Bounds for Matching in Random-Order Streams*, ICALP 2020,
§1, p. 12:2; the explicit bit budgets for the size-only implementation are derived here. -/
noncomputable def greedyMatchingSize : AlgorithmFamily.{u} 1 where
  stateBits n _ := n
  coinBits _ _ := 0
  algorithm V _ _ := greedyMatchingSizeMachine V

open Classical in
private theorem greedy_fold {V : Type u} [Fintype V] (N : ℕ)
    (r : Fin (N + 1) → Fin (2 ^ 0)) (l : List (Edge V)) (C : Finset V) (index : ℕ → ℕ) :
    (l.mapIdx (fun j e => (((0 : Fin 1), some (e, true)), index j))).foldl
        ((streamingImplementation (greedyMatchingSizeMachine V) N).step r) (coverCode[V] C) =
      coverCode[V] (vertexCoverScan C (l.map fun e => e.val.out)).ret := by
  classical
  induction l generalizing C index with
  | nil => rfl
  | cons e l ih =>
    rw [List.mapIdx_cons, List.foldl_cons, List.map_cons]
    by_cases h : e.val.out.1 ∈ C ∨ e.val.out.2 ∈ C
    · simpa [streamingImplementation, greedyMatchingSizeMachine, vertexCoverScan, h] using
        ih C (fun j => index (j + 1))
    · simpa [streamingImplementation, greedyMatchingSizeMachine, vertexCoverScan, h] using
        ih (insert e.val.out.1 (insert e.val.out.2 C)) (fun j => index (j + 1))

open Classical in
/-- On an insertion list the greedy machine outputs half the number of vertices marked by the
vertex-cover scan, for every indexed coin tape. The tape has no effect on this machine.

Sources: Derived here from the scan in Cormen, Leiserson, Rivest and Stein, *Introduction to
Algorithms*, 3rd ed., §35.1 (the first uncovered edge in stream order is chosen). -/
theorem greedyMatchingSizeMachine_output {V : Type u} [Fintype V] (l : List (Edge V))
    (N : ℕ) (r : Fin (N + 1) → Fin (2 ^ 0)) :
    (streamingImplementation (greedyMatchingSizeMachine V) N).output r
        ((passInputs 1 (l.map fun e => (e, true))).mapIdx fun j a => (a, j)) =
      ((approxVertexCover (l.map fun e => e.val.out)).ret.card : ℝ) / 2 := by
  classical
  have hp : passInputs 1 (l.map fun e => (e, true)) =
      ((0 : Fin 1), none) :: l.map (fun e => ((0 : Fin 1), some (e, true))) := by
    simp [passInputs, List.finRange_succ, Function.comp_def]
  have hm : ((l.map fun e => ((0 : Fin 1), some (e, true))).mapIdx fun j a => (a, j + 1)) =
      l.mapIdx (fun j e => (((0 : Fin 1), some (e, true)), j + 1)) := by
    apply List.ext_getElem <;> simp
  rw [StreamingAlgorithm.output, hp, List.mapIdx_cons, List.foldl_cons, hm]
  change (((coverCode[V]).symm _).card : ℝ) / 2 = _
  have hinit : (streamingImplementation (greedyMatchingSizeMachine V) N).step r
      ((streamingImplementation (greedyMatchingSizeMachine V) N).init r) ((0, none), 0) =
      coverCode[V] ∅ := rfl
  rw [hinit, greedy_fold N r l ∅ (fun j => j + 1), Equiv.symm_apply_apply]
  rfl

/-- For every insertion-only listing of `G`, the one-pass `n`-bit machine returns the size of
some maximal matching of `G` with failure probability zero, including on the empty stream.

Sources: A. Bernstein, *Improved Bounds for Matching in Random-Order Streams*, ICALP 2020,
§1, p. 12:2; derived here for the bounded-state machine using `approxVertexCover_matching`. -/
theorem greedyMatchingSize_failure_eq_zero {V : Type u} [Fintype V]
    (G : SimpleGraph V) (l : List (Edge V)) (hl : IsInsertionOnly G l) :
    failureProbability (greedyMatchingSizeMachine V) (l.map fun e => (e, true))
      (IsMaximalMatchingSize G) = 0 := by
  classical
  let pairs := l.map fun e => e.val.out
  have hs : ∀ f ∈ pairs, G.Adj f.1 f.2 := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    apply G.mem_edgeSet.mp
    rw [Sym2.mk_fst_out_snd_out]
    exact (hl.2 e).mp he
  obtain ⟨M, hsub, hpair, hdom, _, hcard⟩ := approxVertexCover_matching G pairs hs
  have hok : IsMaximalMatchingSize G (((approxVertexCover pairs).ret.card : ℝ) / 2) := by
    refine ⟨M, fun f hf => hs f (hsub.subset hf), hpair, ?_, ?_⟩
    · intro e he
      let a : Edge V := ⟨e, G.not_isDiag_of_mem_edgeSet he⟩
      have ha : a ∈ l := (hl.2 a).mpr he
      obtain ⟨f, hf, h⟩ := hdom e.out (List.mem_map.mpr ⟨a, ha, rfl⟩)
      refine ⟨f, hf, ?_⟩
      rcases h with h | h | h | h
      · exact Or.inl (h ▸ e.out_fst_mem)
      · exact Or.inr (h ▸ e.out_fst_mem)
      · exact Or.inl (h ▸ e.out_snd_mem)
      · exact Or.inr (h ▸ e.out_snd_mem)
    · rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
      ring
  simpa [failureProbability, StreamingAlgorithm.failProb, greedyMatchingSizeMachine_output,
    pairs] using hok

/-- For every finite simple graph, averaging the greedy size machine's failure over independent
uniform edge order and machine coins gives zero error for maximal matching size.

Sources: Derived here from the arbitrary-order greedy guarantee of A. Bernstein, *Improved
Bounds for Matching in Random-Order Streams*, ICALP 2020, §1, p. 12:2. -/
theorem greedyMatchingSize_randomOrderFailure_eq_zero {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    randomOrderFailure (greedyMatchingSizeMachine V) G (IsMaximalMatchingSize G) = 0 := by
  classical
  have hen : IsInsertionOnly G (edgeEnumeration G) := by
    constructor
    · apply List.Nodup.map _ (Finset.nodup_toList _)
      intro x y h
      exact Subtype.ext (congrArg (fun a : Edge V => a.val) h)
    · intro e
      constructor
      · intro he
        obtain ⟨x, _, hx⟩ := List.mem_map.mp he
        exact G.mem_edgeFinset.mp (show e.val ∈ G.edgeFinset from
          (congrArg Subtype.val hx) ▸ x.property)
      · intro he
        exact List.mem_map.mpr
          ⟨⟨e.val, G.mem_edgeFinset.mpr he⟩, by simp, Subtype.ext rfl⟩
  have hz (l : List (Edge V)) (hl : l ∈ (edgeEnumeration G).permutations) :
      failureProbability (greedyMatchingSizeMachine V) (l.map fun e => (e, true))
          (IsMaximalMatchingSize G) = 0 := by
    have hp := List.mem_permutations.mp hl
    exact greedyMatchingSize_failure_eq_zero G l
      ⟨hp.nodup_iff.mpr hen.1, fun e => hp.mem_iff.trans (hen.2 e)⟩
  unfold randomOrderFailure
  have hm := List.map_congr_left (l := (edgeEnumeration G).permutations) hz
  rw [hm]
  simp

/-- **A semi-streaming solution for greedy matching size.** With one pass in adversarial
insertion order, the greedy machine uses `n` bits with no accuracy dependence and returns a
maximal matching size with high probability (in fact its error is zero).

Sources: A. Bernstein, *Improved Bounds for Matching in Random-Order Streams*, ICALP 2020,
§1, p. 12:2; the size-only machine and its space and probability certificates are derived here. -/
theorem greedyMatchingSize_solves : SolvesWithHighProbability .insertionOnly
    greedyMatchingSize.{u} (fun _ => 1) (fun _ _ _ G => IsMaximalMatchingSize G) := by
  constructor
  · refine ⟨by decide, fun _ _ _ => zero_lt_one, 1, zero_lt_one, 0, 2, le_rfl, ?_⟩
    intro V _ _ ε _ _
    simp [greedyMatchingSize]
  · refine ⟨1, zero_lt_one, 2, le_rfl, ?_⟩
    intro V _ _ ε _ _ G l hl
    change failureProbability (greedyMatchingSizeMachine V) _ (IsMaximalMatchingSize G) ≤ _
    rw [greedyMatchingSize_failure_eq_zero G l hl]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end MathlibExt.Probability.Streaming.Graph
