/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex

/-!
# Colexicographic ranks of de Bruijn edges

On distinct words of a fixed length at least two, the order by target and then source is a
stable regrouping by last letter of the order by source and then target. Here the vertices
are the prefix and suffix of an edge word, and all vertex comparisons are colexicographic.
We give the order identity and its zero-based finite-set rank formula. These are mathematical
identities over an arbitrary ordered alphabet, not an implementation or a time bound.

## Reference

* M. D. Muggli, B. Alipanahi and C. Boucher, *Building large updatable colored de Bruijn
  graphs via merging*, Bioinformatics 35 (2019), i51–i60, §3.2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.ColexEdgeRank

/-- An edge word `[a] ++ u.reverse ++ [b]`, written with its interior in reverse order.
This representation has one initial and one final symbol, so words have length at least two.

Source: Muggli, Alipanahi and Boucher (2019), §3.2 (an edge is a word with its prefix and suffix
as endpoints). -/
structure Edge (α : Type*) where
  /-- The first symbol. -/
  first : α
  /-- The interior of the word, reversed. -/
  middle : List α
  /-- The last symbol, used as the edge label. -/
  label : α
  deriving DecidableEq

variable {α : Type*}

/-- The reversed prefix of an edge word, omitting the final symbol.

Source: Muggli, Alipanahi and Boucher (2019), §3.2. -/
def Edge.sourceKey (e : Edge α) : List α := e.middle ++ [e.first]

/-- The reversed suffix of an edge word, omitting the initial symbol.

Source: Muggli, Alipanahi and Boucher (2019), §3.2. -/
def Edge.targetKey (e : Edge α) : List α := e.label :: e.middle

variable [LinearOrder α]

/-- Strict order by the source key, with ties broken by the target key (`L` order).

Source: Muggli, Alipanahi and Boucher (2019), §3.2. -/
def SourceLT (d e : Edge α) : Prop :=
  List.Lex (· < ·) d.sourceKey e.sourceKey ∨
    d.sourceKey = e.sourceKey ∧ List.Lex (· < ·) d.targetKey e.targetKey

/-- Strict order by the target key, with ties broken by the source key (`F` order).

Source: Muggli, Alipanahi and Boucher (2019), §3.2. -/
def TargetLT (d e : Edge α) : Prop :=
  List.Lex (· < ·) d.targetKey e.targetKey ∨
    d.targetKey = e.targetKey ∧ List.Lex (· < ·) d.sourceKey e.sourceKey

private theorem lex_snoc {u v : List α} (h : u.length = v.length) (a b : α) :
    List.Lex (· < ·) (u ++ [a]) (v ++ [b]) ↔
      List.Lex (· < ·) u v ∨ u = v ∧ a < b := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [List.lex_singleton_iff]
    | cons x v => simp at h
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have h' : u.length = v.length := by simpa using h
      simp only [List.cons_append, List.cons_lex_cons_iff, ih h', List.cons.injEq,
        and_or_left, and_assoc, or_assoc]

/-- For equal-length edge words, target order compares their final symbols first. Within
one symbol, it agrees with source order (including the case of equal target keys).

Source: Muggli, Alipanahi and Boucher (2019), §3.2, the two relative-order observations. -/
theorem targetLT_iff {d e : Edge α} (h : d.middle.length = e.middle.length) :
    TargetLT d e ↔ d.label < e.label ∨ d.label = e.label ∧ SourceLT d e := by
  by_cases hs : d.label = e.label
  · simp only [TargetLT, SourceLT, Edge.sourceKey, Edge.targetKey, List.cons_lex_cons_iff,
      List.cons.injEq, hs, lt_irrefl, false_or, true_and, lex_snoc h]
    constructor
    · rintro (hl | ⟨_, ht⟩)
      · exact Or.inl (Or.inl hl)
      · exact Or.inl ht
    · rintro ((hl | ⟨hm, ht⟩) | ⟨_, hl⟩)
      · exact Or.inl hl
      · exact Or.inr ⟨hm, Or.inr ⟨hm, ht⟩⟩
      · exact Or.inl hl
  · simp only [TargetLT, Edge.targetKey, List.cons_lex_cons_iff, List.cons.injEq, hs, false_and,
      or_false]

/-- The zero-based position in `F`: the number of edges strictly before this edge in target
order. The `Finset` represents distinct edge words.

Source: Muggli, Alipanahi and Boucher (2019), §3.2, the displayed position formula. -/
noncomputable def targetRank (E : Finset (Edge α)) (e : Edge α) : ℕ := by
  classical
  exact (E.filter fun d => TargetLT d e).card

open Classical in
/-- For a finite set of edge words of one common length and a member `e` of it, the zero-based
position of `e` in `F` is the number of edges with smaller labels plus the number of edges with
the same label strictly before `e` in `L`. The second summand is the paper's inclusive rank
of `e` in `L` minus one.

Source: Muggli, Alipanahi and Boucher (2019), §3.2, the displayed position formula. -/
theorem targetRank_eq (E : Finset (Edge α)) {e : Edge α} {l : ℕ}
    (hlen : ∀ d ∈ E, d.middle.length = l) (he : e ∈ E) :
    targetRank E e = (E.filter fun d => d.label < e.label).card +
      (E.filter fun d => d.label = e.label ∧ SourceLT d e).card := by
  let earlier := E.filter fun d => d.label < e.label
  let same := E.filter fun d => d.label = e.label ∧ SourceLT d e
  have hunion : (E.filter fun d => TargetLT d e) = earlier ∪ same := by
    ext d
    by_cases hd : d ∈ E
    · simp [earlier, same, hd, targetLT_iff ((hlen d hd).trans (hlen e he).symm)]
    · simp [earlier, same, hd]
  have hdis : Disjoint earlier same := by
    refine Finset.disjoint_left.mpr fun d hd hs => ?_
    have hlt := (Finset.mem_filter.mp hd).2
    have heq := (Finset.mem_filter.mp hs).2.1
    exact (ne_of_lt hlt) heq
  change (E.filter fun d => TargetLT d e).card = earlier.card + same.card
  rw [hunion, Finset.card_union_of_disjoint hdis]

end Cslib.Bioinformatics.Assembly.ColexEdgeRank
