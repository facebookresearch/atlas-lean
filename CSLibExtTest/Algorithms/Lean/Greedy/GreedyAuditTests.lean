/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit
public meta import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit

/-!
# Tests for the index of greedy optimality theorems

Each `example` in the first four sections restates a declaration listed in
`CSLibExt/Algorithms/Lean/Greedy/GreedyAudit.lean` with the provider's own hypotheses, passed by
name, so that a provider change that adds or renames a hypothesis, or changes a conclusion or a
definition, breaks this file. The last sections check `matroidGreedy_isBase_sum_le` and
`huffman_pathCode_optimal` on concrete inputs, and the boundary cases that the index names: a
negative weight, the oracle that accepts no set, an activity of zero duration and a one-symbol
Huffman input, and one furthest-in-future run against a first-in-first-out trace.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GreedyAuditTests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Cslib.Algorithms.Lean.GraphicMatroid
  Cslib.Algorithms.Lean.OfflineCaching

universe u v

/-! ### Matroids -/

example {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (es : List α) :
    M.Indep ↑(matroidGreedy indep es).ret ∧ ∀ x ∈ (matroidGreedy indep es).ret, x ∈ es :=
  matroidGreedy_indep hind es

example {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (es : List α)
    (hground : ∀ x, x ∈ M.E ↔ x ∈ es) :
    M.IsBase ↑(matroidGreedy indep es).ret :=
  matroidGreedy_isBase hind es hground

example {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (w : α → ℕ) {es : List α}
    (hsorted : es.Pairwise fun a b => w b ≤ w a) {I : Finset α} (hI : M.Indep ↑I)
    (hIes : ∀ x ∈ I, x ∈ es) :
    ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x :=
  matroidGreedy_optimal hind w hsorted hI hIes

example {α : Type u} [DecidableEq α] (indep : Finset α → Bool) :
    IsIndepSystem indep ↔
      indep ∅ = true ∧ ∀ ⦃S T : Finset α⦄, T ⊆ S → indep S = true → indep T = true :=
  ⟨fun h => ⟨h.empty, h.subset⟩, fun h => ⟨h.1, h.2⟩⟩

example {α : Type u} [DecidableEq α] [Finite α] (indep : Finset α → Bool) :
    GreedyOptimal indep ↔
      ∀ (w : α → ℕ) (es : List α), es.Nodup → (∀ x, x ∈ es) →
        (es.Pairwise fun a b => w b ≤ w a) →
          ∀ I, indep I = true → ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x :=
  Iff.rfl

example {α : Type u} [DecidableEq α] [Finite α] {indep : Finset α → Bool}
    (hsys : IsIndepSystem indep) (hopt : GreedyOptimal indep) :
    ∃ M : Matroid α, M.E = Set.univ ∧ ∀ S : Finset α, M.Indep ↑S ↔ indep S = true :=
  exists_matroid_of_greedyOptimal hsys hopt

example {α : Type u} [DecidableEq α] [Finite α] {indep : Finset α → Bool}
    (hsys : IsIndepSystem indep) :
    GreedyOptimal indep ↔
      ∃ M : Matroid α, M.E = Set.univ ∧ ∀ S : Finset α, M.Indep ↑S ↔ indep S = true :=
  greedyOptimal_iff_exists_matroid hsys

example {V : Type u} [Finite V] {G : SimpleGraph V} {I : Set (Sym2 V)} :
    (graphicMatroid G).Indep I ↔ I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic :=
  graphicMatroid_indep

example {V : Type u} [Finite V] (G : SimpleGraph V) : (graphicMatroid G).E = G.edgeSet :=
  graphicMatroid_E G

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) :
    forestOracle G S = true ↔ (graphicMatroid G).Indep ↑S :=
  forestOracle_iff S

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (es : List (Sym2 V)) :
    IsForestSet G ↑(matroidGreedy (forestOracle G) es).ret :=
  kruskal_isForest es

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) {es : List (Sym2 V)} (hsorted : es.Pairwise fun a b => w b ≤ w a)
    {I : Finset (Sym2 V)} (hI : IsForestSet G ↑I) (hIes : ∀ x ∈ I, x ∈ es) :
    ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy (forestOracle G) es).ret, w x :=
  kruskal_optimal w hsorted hI hIes

example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {es : List (Sym2 V)} (hground : ∀ x, x ∈ G.edgeSet ↔ x ∈ es) :
    (graphicMatroid G).IsBase ↑(matroidGreedy (forestOracle G) es).ret :=
  kruskal_isBase hground

/-! ### Interval scheduling -/

example {ι : Type u} {τ : Type v} [LinearOrder τ] (start finish : ι → τ) (a b : ι) :
    IntervalCompatible start finish a b ↔ finish a ≤ start b ∨ finish b ≤ start a :=
  Iff.rfl

example {ι : Type u} {τ : Type v} [LinearOrder τ] (start finish : ι → τ) (xs : List ι)
    (hproper : ∀ a ∈ xs, start a < finish a) :
    (intervalSchedule start finish xs).ret.Subperm xs ∧
      List.Pairwise (IntervalCompatible start finish) (intervalSchedule start finish xs).ret ∧
      ∀ ys, ys.Subperm xs → List.Pairwise (IntervalCompatible start finish) ys →
        ys.length ≤ (intervalSchedule start finish xs).ret.length :=
  intervalSchedule_correct start finish xs hproper

/-! ### Huffman coding -/

example {α : Type u} {β : Type v} (code : α → List β) :
    MathlibExt.InformationTheory.IsPrefixFree code ↔
      ∀ ⦃a₁ a₂ : α⦄, a₁ ≠ a₂ → ¬ code a₁ <+: code a₂ :=
  Iff.rfl

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} (hne : input ≠ [])
    (hnd : (input.map Prod.fst).Nodup) :
    (huffman input).isSome :=
  huffman_isSome hne hnd

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} :
    huffman input = none ↔ input = [] ∨ ¬(input.map Prod.fst).Nodup :=
  huffman_eq_none_iff

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree competitor : HuffmanTree α}
    (hresult : huffman input = some tree) (hcompetitor : competitor.Admissible input) :
    tree.weightedPathLength ≤ competitor.weightedPathLength :=
  huffman_optimal hresult hcompetitor

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree competitor : HuffmanTree α}
    (hresult : huffman input = some tree) (hcompetitor : competitor.Admissible input) :
    tree.encodedLength ≤ competitor.encodedLength :=
  huffman_encodedLength_optimal hresult hcompetitor

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree : HuffmanTree α}
    {code : α → List Bool} (hresult : huffman input = some tree)
    (hcode : MathlibExt.InformationTheory.IsPrefixFree
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1) :
    tree.weightedPathLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum :=
  huffman_optimal_prefixFree hresult hcode

example {α : Type u} [DecidableEq α] {input : List (α × ℕ)} {tree : HuffmanTree α}
    {code : α → List Bool} (hresult : huffman input = some tree)
    (hcode : MathlibExt.InformationTheory.IsPrefixFree
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)
    (hnonempty : ∀ pair ∈ input, 0 < pair.2 → code pair.1 ≠ []) :
    tree.encodedLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum :=
  huffman_encodedLength_optimal_prefixFree hresult hcode hnonempty

/-! ### Offline caching -/

example {α : Type u} (events : List (CacheEvent α)) :
    misses events = events.countP CacheEvent.isMiss :=
  rfl

example {α : Type u} [DecidableEq α] (capacity : ℕ) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity)
    (events : List (CacheEvent α)) (finalCache : List α)
    (hlegal : (cacheLTS capacity).MTr initialCache events finalCache)
    (hrequests : events.map CacheEvent.request = requests) :
    misses (furthestInFuture capacity requests initialCache).1 ≤ misses events :=
  furthestInFuture_misses_le capacity requests initialCache hnodup hcapacity events finalCache
    hlegal hrequests

example {α : Type u} [DecidableEq α] (capacity : ℕ) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity) :
    let output := furthestInFuture capacity requests initialCache
    (cacheLTS capacity).MTr initialCache output.1 output.2 ∧
      output.1.map (fun event => match event with
        | .hit request => request | .miss request _ => request) = requests ∧
      output.2.Nodup ∧ output.2.length ≤ capacity :=
  furthestInFuture_legal capacity requests initialCache hnodup hcapacity

/-! ### `matroidGreedy_isBase_sum_le` -/

/-- The uniform matroid of rank two on `Fin 3`. -/
private def uniform23 : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset Set.univ (fun I : Finset (Fin 3) => I.card ≤ 2) (by simp)
    (fun _ _ hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (fun I J hI hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨e, heJ, heI, by rw [Finset.card_insert_of_notMem heI]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

private def atMostTwo (S : Finset (Fin 3)) : Bool := decide (S.card ≤ 2)

private theorem atMostTwo_iff : ∀ S, atMostTwo S = true ↔ uniform23.Indep ↑S := by
  intro S
  simp only [uniform23, IndepMatroid.matroid_Indep, atMostTwo, decide_eq_true_eq]
  exact (IndepMatroid.ofFinset_indep (α := Fin 3) Set.univ (fun I : Finset (Fin 3) => I.card ≤ 2)
    _ _ _ _ (I := S)).symm

private theorem uniform23_ground (es : List (Fin 3)) (hes : ∀ x, x ∈ es) :
    ∀ x, x ∈ uniform23.E ↔ x ∈ es :=
  fun x => ⟨fun _ => hes x, fun _ => Set.mem_univ x⟩

/-- Weights `4, 0, 1`, with a zero: listed in nonincreasing order as `0, 2, 1`. -/
private def wZero : Fin 3 → ℤ
  | 0 => 4
  | 1 => 0
  | 2 => 1

example : (matroidGreedy atMostTwo [0, 2, 1]).ret = {0, 2} := by decide

example : uniform23.IsBase ↑(matroidGreedy atMostTwo [0, 2, 1]).ret :=
  (matroidGreedy_isBase_sum_le atMostTwo_iff wZero (fun x _ => by fin_cases x <;> decide)
    (uniform23_ground _ (by decide)) (by decide)).1

example : ∑ x ∈ ({0, 1} : Finset (Fin 3)), wZero x ≤
    ∑ x ∈ (matroidGreedy atMostTwo [0, 2, 1]).ret, wZero x :=
  (matroidGreedy_isBase_sum_le atMostTwo_iff wZero (fun x _ => by fin_cases x <;> decide)
    (uniform23_ground _ (by decide)) (by decide)).2 {0, 1} ((atMostTwo_iff _).1 (by decide))

/-- Negative weights `-1, -2, -3`, in nonincreasing order: the scan returns the base `{0, 1}`,
of weight `-3`, and the empty set weighs more. -/
private def wNeg : Fin 3 → ℤ
  | 0 => -1
  | 1 => -2
  | 2 => -3

example : (matroidGreedy atMostTwo [0, 1, 2]).ret = {0, 1} := by decide

example : uniform23.IsBase ↑(matroidGreedy atMostTwo [0, 1, 2]).ret :=
  matroidGreedy_isBase atMostTwo_iff [0, 1, 2] (uniform23_ground _ (by decide))

example : ¬ ∀ I : Finset (Fin 3), uniform23.Indep ↑I →
    ∑ x ∈ I, wNeg x ≤ ∑ x ∈ (matroidGreedy atMostTwo [0, 1, 2]).ret, wNeg x := fun h =>
  absurd (h ∅ ((atMostTwo_iff _).1 (by decide))) (by decide)

/-- With integer weights that are nonnegative on the edges, Kruskal's algorithm returns a
spanning forest of maximum weight. -/
example {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℤ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {es : List (Sym2 V)}
    (hground : ∀ e, e ∈ G.edgeSet ↔ e ∈ es) (hsorted : es.Pairwise fun a b => w b ≤ w a) :
    (graphicMatroid G).IsBase ↑(matroidGreedy (forestOracle G) es).ret ∧
      ∀ I : Finset (Sym2 V), IsForestSet G ↑I →
        ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy (forestOracle G) es).ret, w x := by
  have h := matroidGreedy_isBase_sum_le (M := graphicMatroid G) forestOracle_iff w hw hground
    hsorted
  exact ⟨h.1, fun I hI => h.2 I (graphicMatroid_indep.2 hI)⟩

/-! ### The empty-set condition of `IsIndepSystem` -/

/-- The oracle that accepts no set. -/
private def acceptsNone : Finset (Fin 3) → Bool := fun _ => false

example : ∀ ⦃S T : Finset (Fin 3)⦄, T ⊆ S → acceptsNone S = true → acceptsNone T = true :=
  fun _ _ _ h => by simp [acceptsNone] at h

example : GreedyOptimal acceptsNone := fun _ _ _ _ _ I hI => by simp [acceptsNone] at hI

example : ¬ ∃ M : Matroid (Fin 3), M.E = Set.univ ∧
    ∀ S : Finset (Fin 3), M.Indep ↑S ↔ acceptsNone S = true := by
  rintro ⟨M, -, hM⟩
  have h := (hM ∅).1 (by simp)
  simp [acceptsNone] at h

/-! ### Interval scheduling: an activity of zero duration -/

/-- The activity `[1, 1)` of zero duration, then `[0, 1)`, as `(start, finish)` pairs. -/
private def zeroFirst : List (ℕ × ℕ) := [(1, 1), (0, 1)]

example : ¬ ∀ a ∈ zeroFirst, a.1 < a.2 := by decide

example : List.Pairwise (IntervalCompatible Prod.fst Prod.snd) zeroFirst := by
  simp [zeroFirst, IntervalCompatible]

#guard (intervalSchedule Prod.fst Prod.snd zeroFirst).ret.length == 1

/-! ### `huffman_pathCode_optimal` -/

private def fourSymbols : List (ℕ × ℕ) := [(0, 5), (1, 2), (2, 2), (3, 1)]

/-- The fixed-length code with two bits per symbol. -/
private def twoBits : ℕ → List Bool
  | 0 => [false, false]
  | 1 => [false, true]
  | 2 => [true, false]
  | _ => [true, true]

private theorem twoBits_prefixFree :
    MathlibExt.InformationTheory.IsPrefixFree
      fun a : {a // a ∈ fourSymbols.map Prod.fst} => twoBits a.1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  simp only [fourSymbols, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | (dsimp only; decide)

#guard ((huffman fourSymbols).map fun tree =>
    fourSymbols.map fun pair => ((tree.pathCode? pair.1).getD []).length) ==
  some [1, 3, 2, 3]

#guard ((huffman fourSymbols).map fun tree =>
    (fourSymbols.map fun pair => pair.2 * ((tree.pathCode? pair.1).getD []).length).sum) ==
  some 18

#guard (fourSymbols.map fun pair => pair.2 * (twoBits pair.1).length).sum == 20

example {tree : HuffmanTree ℕ} (h : huffman fourSymbols = some tree) :
    (fourSymbols.map fun pair => pair.2 * ((tree.pathCode? pair.1).getD []).length).sum ≤ 20 :=
  (huffman_pathCode_optimal h).2 twoBits twoBits_prefixFree

/-- The path code is prefix-free on the input's symbols: the codeword of `0` is not a prefix of
the codeword of `2`. -/
example {tree : HuffmanTree ℕ} (h : huffman fourSymbols = some tree) :
    ¬ (tree.pathCode? 0).getD [] <+: (tree.pathCode? 2).getD [] :=
  (huffman_pathCode_optimal h).1 (a₁ := ⟨0, by decide⟩) (a₂ := ⟨2, by decide⟩)
    fun heq => by simp at heq

private def oneSymbol : List (Unit × ℕ) := [((), 5)]

/-- On a one-symbol input the path code is the empty word, so no codeword needs to be nonempty;
the encoder's own codeword for a lone symbol is `[false]`. -/
example : ∃ tree : HuffmanTree Unit, huffman oneSymbol = some tree ∧
    tree.pathCode? () = some [] ∧ tree.code? () = some [false] :=
  ⟨.leaf () 5, by decide +kernel, rfl, rfl⟩

example {tree : HuffmanTree Unit} (h : huffman oneSymbol = some tree) :
    (oneSymbol.map fun pair => pair.2 * ((tree.pathCode? pair.1).getD []).length).sum ≤ 0 :=
  (huffman_pathCode_optimal h).2 (fun _ => []) fun _ _ hne => (hne (Subtype.ext rfl)).elim

/-! ### Furthest-in-future against a first-in-first-out trace -/

/-- The first-in-first-out trace with capacity two on the requests `1, 2, 3, 1`, from the empty
cache: four misses. -/
private theorem fifoTrace : (cacheLTS (α := ℕ) 2).MTr []
    [.miss 1 none, .miss 2 none, .miss 3 (some 1), .miss 1 (some 2)] [1, 3] :=
  .stepL (s2 := [1]) (by simp only [cacheLTS]; decide)
    (.stepL (s2 := [2, 1]) (by simp only [cacheLTS]; decide)
      (.stepL (s2 := [3, 2]) (by simp only [cacheLTS]; decide)
        (.stepL (s2 := [1, 3]) (by simp only [cacheLTS]; decide) .refl)))

example : misses (furthestInFuture 2 [1, 2, 3, 1] ([] : List ℕ)).1 ≤ 4 :=
  furthestInFuture_misses_le 2 [1, 2, 3, 1] [] (by decide) (by decide) _ _ fifoTrace rfl

#guard misses (furthestInFuture 2 [1, 2, 3, 1] ([] : List ℕ)).1 == 3

#print axioms matroidGreedy_isBase_sum_le
#print axioms huffman_pathCode_optimal

end Cslib.Algorithms.Lean.GreedyAuditTests
