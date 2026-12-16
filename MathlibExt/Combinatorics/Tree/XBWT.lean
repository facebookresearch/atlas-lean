/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Destutter

/-!
# Runs of words and the XBWT of edge-labelled forests

A *run* of a word is a maximal block of equal consecutive letters, and `runCount l` is the number
of runs of `l`. An *edge-labelled forest* (`LabelledForest`) on a finite vertex type gives every
non-root vertex its parent and the label of the edge from that parent. The *upward label* of a
vertex (`LabelledForest.upLabel`) is the word read on the path from the vertex up to its root,
and its *outgoing labels* (`LabelledForest.outLabels`) are the labels of the edges to its
children. An *eXtended Burrows–Wheeler transform* (`LabelledForest.IsXBWT`) of the forest lists
the vertices in lexicographically nondecreasing order of their upward labels, with ties in any
order, and concatenates the outgoing labels of the vertices in this order, in any order within a
vertex.

## Main results

* `runCount_append_cons_le`: inserting one letter into a word adds at most two runs.
* `runCount_le_of_sublist`: if `l₀` is a sublist of `l`, then
  `runCount l ≤ runCount l₀ + 2 * (l.length - l₀.length)`.
* `runCount_flatMap_replicate`: replacing every letter by a block of copies of itself gives a word
  with as many runs as the word obtained by deleting the letters whose block is empty.
* `runCount_map_eq_of_pairwise`: if a nondecreasing list and a strictly increasing list have the
  same elements, then their images under any map have the same number of runs.
* `LabelledForest.IsXBWT.coe_eq_sum_outLabels`: an XBWT lists every edge label exactly once.

## References

* T. Gagie, G. Gourdel and G. Manzini, *Compressing and Indexing Aligned Readsets*,
  arXiv:1809.07320v5 (2021), Sections 1, 2.3 and 3; WABI 2021, LIPIcs 201, Paper 13.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Tree.XBWT

open scoped List

variable {α β : Type*}

section Runs

variable [DecidableEq α]

/-- **Number of runs of a word.** `runCount l` is the number of maximal blocks of equal
consecutive letters of `l`: `runCount [] = 0`, and `runCount (a :: l)` is `runCount l` when `l`
starts with `a` and `runCount l + 1` otherwise.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 1 (a run is a maximal non-empty unary substring). -/
def runCount : List α → ℕ
  | [] => 0
  | a :: l => runCount l + if l.head? = some a then 0 else 1

private theorem runCount_cons (a : α) (l : List α) :
    runCount (a :: l) = runCount l + if l.head? = some a then 0 else 1 := rfl

private theorem runCount_cons_cons_self (a : α) (l : List α) :
    runCount (a :: a :: l) = runCount (a :: l) := by
  simp [runCount_cons (l := a :: l)]

private theorem runCount_cons_le (a : α) (l : List α) : runCount (a :: l) ≤ runCount l + 1 := by
  rw [runCount_cons]
  split_ifs <;> omega

private theorem runCount_append_le (l₁ l₂ : List α) :
    runCount (l₁ ++ l₂) ≤ runCount l₁ + runCount l₂ := by
  induction l₁ with
  | nil => simp [runCount]
  | cons a l₁ ih =>
    rcases l₁ with _ | ⟨b, l₁⟩
    · have := runCount_cons_le a l₂
      simp only [List.nil_append, List.cons_append] at this ⊢
      have h1 : runCount [a] = 1 := rfl
      omega
    · have e1 : runCount ((a :: b :: l₁) ++ l₂) =
          runCount ((b :: l₁) ++ l₂) + (if b = a then 0 else 1) := by
        simp [runCount_cons]
      have e2 : runCount (a :: b :: l₁) = runCount (b :: l₁) + (if b = a then 0 else 1) := by
        simp [runCount_cons]
      rw [e1, e2]
      split_ifs <;> omega

private theorem le_runCount_append (l₁ l₂ : List α) :
    runCount l₁ + runCount l₂ ≤ runCount (l₁ ++ l₂) + 1 := by
  induction l₁ with
  | nil => simp [runCount]
  | cons a l₁ ih =>
    rcases l₁ with _ | ⟨b, l₁⟩
    · have h1 : runCount [a] = 1 := rfl
      simp only [List.nil_append, List.cons_append, h1, runCount_cons a l₂]
      omega
    · have e1 : runCount ((a :: b :: l₁) ++ l₂) =
          runCount ((b :: l₁) ++ l₂) + (if b = a then 0 else 1) := by
        simp [runCount_cons]
      have e2 : runCount (a :: b :: l₁) = runCount (b :: l₁) + (if b = a then 0 else 1) := by
        simp [runCount_cons]
      rw [e1, e2]
      split_ifs <;> omega

/-- **Inserting a letter adds at most two runs.** For words `l₁`, `l₂` and a letter `a`,
`runCount (l₁ ++ a :: l₂) ≤ runCount (l₁ ++ l₂) + 2`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (a symbol in the middle of a run of a
different symbol creates two additional runs). -/
theorem runCount_append_cons_le (l₁ l₂ : List α) (a : α) :
    runCount (l₁ ++ a :: l₂) ≤ runCount (l₁ ++ l₂) + 2 := by
  have h1 := runCount_append_le l₁ (a :: l₂)
  have h2 := le_runCount_append l₁ l₂
  have h3 := runCount_cons_le a l₂
  omega

omit [DecidableEq α] in
private theorem exists_eq_append_cons_of_sublist {l₀ l : List α} (h : l₀ <+ l) (hne : l₀ ≠ l) :
    ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ l₀ <+ l₁ ++ l₂ := by
  induction h with
  | slnil => exact absurd rfl hne
  | cons a h _ => exact ⟨[], a, _, rfl, h⟩
  | cons_cons a _ ih =>
    obtain ⟨l₁, b, l₂, rfl, hs⟩ := ih fun e => hne (e ▸ rfl)
    exact ⟨a :: l₁, b, l₂, rfl, hs.cons_cons a⟩

/-- **Deleting letters removes at most two runs per letter.** If `l₀` is a sublist of `l`, then
`runCount l ≤ runCount l₀ + 2 * (l.length - l₀.length)`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (each extra symbol creates at most two
additional runs). -/
theorem runCount_le_of_sublist {l₀ l : List α} (h : l₀ <+ l) :
    runCount l ≤ runCount l₀ + 2 * (l.length - l₀.length) := by
  induction hn : l.length - l₀.length generalizing l with
  | zero =>
    obtain rfl := h.eq_of_length_le (by omega)
    omega
  | succ n ih =>
    have hne : l₀ ≠ l := by
      rintro rfl
      omega
    obtain ⟨l₁, a, l₂, rfl, hs⟩ := exists_eq_append_cons_of_sublist h hne
    have hlen : (l₁ ++ l₂).length - l₀.length = n := by
      simp only [List.length_append, List.length_cons] at hn ⊢
      omega
    have h1 := ih hs hlen
    have h2 := runCount_append_cons_le l₁ l₂ a
    omega

private theorem runCount_replicate_append (n : ℕ) (a : α) (l : List α) :
    runCount (List.replicate (n + 1) a ++ l) = runCount (a :: l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : (List.replicate (n + 1) a ++ l).head? = some a := by
      simp [List.replicate_succ]
    rw [List.replicate_succ, List.cons_append, runCount_cons, hh]
    simpa using ih

omit [DecidableEq α] in
private theorem head?_flatMap_replicate (l : List β) (c : β → ℕ) (g : β → α) :
    (l.flatMap fun x => List.replicate (c x) (g x)).head? =
      ((l.filter fun x => c x ≠ 0).map g).head? := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.filter_cons]
    rcases h : c x with _ | n
    · simpa [h] using ih
    · simp [List.replicate_succ]

/-- **Replacing letters by blocks keeps the runs.** For a list `l`, block lengths `c` and letters
`g`, the word obtained by replacing each `x ∈ l` by `c x` copies of `g x` has as many runs as the
word `g x` over the `x ∈ l` with `c x ≠ 0`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 1 (each symbol replaced by a run of the
same symbol). -/
theorem runCount_flatMap_replicate (l : List β) (c : β → ℕ) (g : β → α) :
    runCount (l.flatMap fun x => List.replicate (c x) (g x)) =
      runCount ((l.filter fun x => c x ≠ 0).map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.filter_cons]
    rcases h : c x with _ | n
    · simpa [h] using ih
    · have hx : decide (n + 1 ≠ 0) = true := by simp
      simp only [hx, ↓reduceIte]
      rw [List.map_cons, runCount_replicate_append, runCount_cons, runCount_cons,
        head?_flatMap_replicate, ih]

/-- **Runs do not see injective relabelling.** For an injective map `f`,
`runCount (l.map f) = runCount l`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 1 (a run is a maximal non-empty unary substring). -/
theorem runCount_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (l : List α) : runCount (l.map f) = runCount l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, runCount_cons, runCount_cons, ih, List.head?_map]
    congr 1
    rcases l.head? with _ | b
    · rfl
    · simp [hf.eq_iff]

private theorem head?_destutter' [DecidableEq β] (l : List β) (b : β) :
    (l.destutter' (· ≠ ·) b).head? = some b := by
  induction l generalizing b with
  | nil => simp [List.destutter'_nil]
  | cons c l ih =>
    by_cases h : b ≠ c
    · rw [List.destutter'_cons_pos (h := h)]
      rfl
    · rw [List.destutter'_cons_neg (h := h)]
      exact ih b

private theorem runCount_map_destutter' [DecidableEq β] (g : β → α) (l : List β) (a : β) :
    runCount ((a :: l).map g) = runCount ((l.destutter' (· ≠ ·) a).map g) := by
  induction l generalizing a with
  | nil => simp [List.destutter'_nil]
  | cons b l ih =>
    by_cases h : a ≠ b
    · have hd : (l.destutter' Ne b).head? = some b := head?_destutter' l b
      rw [List.destutter'_cons_pos (h := h), List.map_cons (f := g) (a := a) (l := b :: l),
        runCount_cons, ih b, List.map_cons (f := g) (a := a), runCount_cons (g a)]
      simp only [List.head?_map, hd, List.head?_cons]
    · obtain rfl := not_not.mp h
      rw [List.destutter'_cons_neg (h := h), ← ih a, List.map_cons, List.map_cons,
        runCount_cons_cons_self]

/-- **Stuttering keys keep the runs of their images.** Let `K` be a list sorted in nondecreasing
order and `K'` a list sorted in strictly increasing order, with the same elements. Then for every
map `g`, `runCount (K.map g) = runCount (K'.map g)`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 1 (vertices with equal sort keys are
adjacent and carry the same symbol). -/
theorem runCount_map_eq_of_pairwise [LinearOrder β] {K K' : List β}
    (hK : K.Pairwise (· ≤ ·)) (hK' : K'.Pairwise (· < ·)) (hmem : ∀ x, x ∈ K ↔ x ∈ K')
    (g : β → α) : runCount (K.map g) = runCount (K'.map g) := by
  have h1 : runCount (K.map g) = runCount ((K.destutter (· ≠ ·)).map g) := by
    cases K with
    | nil => rfl
    | cons a K =>
      rw [List.destutter_cons']
      exact runCount_map_destutter' g K a
  have : Std.Antisymm (fun x y : β => x ≤ y) := ⟨fun _ _ => le_antisymm⟩
  have h2 : K.destutter (· ≠ ·) = K.dedup := hK.destutter_eq_dedup
  have h3 : K.dedup = K' := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a))
      ?_ hK' ?_
    · exact ((List.Pairwise.sublist (List.dedup_sublist K) hK).and (List.nodup_dedup K)).imp
        fun h => lt_of_le_of_ne h.1 h.2
    · exact (List.perm_ext_iff_of_nodup (List.nodup_dedup K) (hK'.imp ne_of_lt)).2
        fun x => by rw [List.mem_dedup, hmem]
  rw [h1, h2, h3]

end Runs

/-- **Edge-labelled forest.** A forest on the vertex type `V` with edges labelled in `α`:
`parent v` is `none` when `v` is a root and `some (u, a)` when `v` is a child of `u` along an edge
labelled `a`, and `depth` drops by one from each child to its parent.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (directed edge-labelled trees and forests). -/
structure LabelledForest (V : Type*) (α : Type*) where
  parent : V → Option (V × α)
  depth : V → ℕ
  depth_parent : ∀ v u a, parent v = some (u, a) → depth v = depth u + 1

namespace LabelledForest

variable {V : Type*} (T : LabelledForest V α)

/-- **Upward label within a number of steps.** `T.upLabelWithin k v` lists the labels of the
first `k` edges on the path from `v` up to its root, stopping at the root: it is `[]` when
`k = 0` or `T.parent v = none`, and `a :: T.upLabelWithin k u` for `k + 1` when
`T.parent v = some (u, a)`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (labels of the upward path from a vertex to the root). -/
def upLabelWithin : ℕ → V → List α
  | 0, _ => []
  | k + 1, v =>
    match T.parent v with
    | none => []
    | some (u, a) => a :: upLabelWithin k u

/-- **Upward label of a vertex.** `T.upLabel v = T.upLabelWithin (T.depth v) v`; by
`upLabel_eq_cons` and `upLabel_eq_nil` it is the word read on the path from `v` up to its root,
starting with the label of the edge into `v`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (the string spelling the labels in the upward path from
each vertex to the root). -/
def upLabel (v : V) : List α := T.upLabelWithin (T.depth v) v

/-- **Upward label of a child.** If `T.parent v = some (u, a)`, then
`T.upLabel v = a :: T.upLabel u`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (upward paths from a vertex to the root). -/
theorem upLabel_eq_cons {v u : V} {a : α} (h : T.parent v = some (u, a)) :
    T.upLabel v = a :: T.upLabel u := by
  unfold upLabel
  rw [T.depth_parent v u a h]
  simp [upLabelWithin, h]

/-- **Upward label of a root.** If `T.parent v = none`, then `T.upLabel v = []`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (the root has the empty upward path). -/
theorem upLabel_eq_nil {v : V} (h : T.parent v = none) : T.upLabel v = [] := by
  unfold upLabel
  cases T.depth v <;> simp [upLabelWithin, h]

section Finite

variable [Fintype V] [DecidableEq V]

/-- **Outgoing labels of a vertex.** The multiset of the labels of the edges from `v` to its
children: the sum over all vertices `c` of `{a}` when `T.parent c = some (v, a)` and of `0`
otherwise.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (the labels on the outgoing edges of each vertex). -/
def outLabels (v : V) : Multiset α :=
  ∑ c, match T.parent c with
    | some (u, a) => if u = v then {a} else 0
    | none => 0

/-- **Counting an outgoing label.** For a letter `a`, the multiplicity of `a` in
`T.outLabels v` is the number of vertices `c` with `T.parent c = some (v, a)`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (one outgoing label for each edge). -/
theorem count_outLabels [DecidableEq α] (v : V) (a : α) :
    (T.outLabels v).count a =
      (Finset.univ.filter fun c => T.parent c = some (v, a)).card := by
  rw [outLabels, Multiset.count_sum', Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases h : T.parent c with _ | ⟨u, b⟩
  · simp
  · by_cases hu : u = v
    · subst hu
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb, Ne.symm hb]
    · simp [hu]

/-- **Number of outgoing labels.** The cardinality of `T.outLabels v` is the number of children
of `v`, the vertices `c` with `(T.parent c).map Prod.fst = some v`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (one outgoing label for each edge). -/
theorem card_outLabels (v : V) :
    Multiset.card (T.outLabels v) =
      (Finset.univ.filter fun c => (T.parent c).map Prod.fst = some v).card := by
  rw [outLabels, Multiset.card_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases h : T.parent c with _ | ⟨u, b⟩
  · simp
  · by_cases hu : u = v <;> simp [hu]

/-- **Membership in the outgoing labels.** `a ∈ T.outLabels v` exactly when some vertex `c`
has `T.parent c = some (v, a)`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (the labels on the outgoing edges of each vertex). -/
theorem mem_outLabels (v : V) (a : α) :
    a ∈ T.outLabels v ↔ ∃ c, T.parent c = some (v, a) := by
  classical
  rw [← Multiset.count_pos, count_outLabels, Finset.card_pos]
  simp [Finset.Nonempty]

/-- **XBWT of an edge-labelled forest.** `T.IsXBWT L` holds when `L` is obtained by listing all
vertices of `T`, each exactly once, in nondecreasing order of their upward labels for the
lexicographic order on `List α` (a proper prefix comes first; ties in any order), and
concatenating, for each vertex in this order, a list of its outgoing labels (in any order).

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (vertices sorted by the labels of their upward paths, ties
broken arbitrarily, listing the labels on the outgoing edges of each vertex). -/
def IsXBWT [LinearOrder α] (L : List α) : Prop :=
  ∃ (ord : List V) (out : V → List α), ord.Nodup ∧ (∀ v, v ∈ ord) ∧
    ord.Pairwise (fun u v => T.upLabel u ≤ T.upLabel v) ∧
    (∀ v, (out v : Multiset α) = T.outLabels v) ∧ L = (ord.map out).flatten

/-- **An XBWT lists every edge label once.** If `T.IsXBWT L`, then the multiset of letters of `L`
is `∑ v, T.outLabels v`.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 2.3 (the label array lists the labels on the outgoing edges of
each vertex). -/
theorem IsXBWT.coe_eq_sum_outLabels [LinearOrder α] {L : List α} (h : T.IsXBWT L) :
    (L : Multiset α) = ∑ v, T.outLabels v := by
  obtain ⟨ord, out, hnd, hall, -, hout, rfl⟩ := h
  have hsum : ((ord.map out).flatten : Multiset α) = (ord.map fun v => T.outLabels v).sum := by
    clear hnd hall
    induction ord with
    | nil => rfl
    | cons v ord ih =>
      rw [List.map_cons, List.flatten_cons, ← Multiset.coe_add, ih, List.map_cons,
        List.sum_cons, hout]
  rw [hsum, ← List.sum_toFinset _ hnd]
  congr 1
  ext v
  simp [hall v]

end Finite

end LabelledForest

end MathlibExt.Combinatorics.Tree.XBWT
