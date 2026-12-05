/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import MathlibExt.Combinatorics.OrderedJaccard

/-!
# Ordered Jaccard index of the k-mer sets of two paralogs

Išerić, Alkan, Hach and Numanagić (2022) compare two candidate copies `s` and `s'` of a segmental
duplication through their `k`-mer sets `K(s)` and `K(s')`. Their ordered Jaccard index
`Ĵ(s, s') = (s ⊛ s') / |K(s) ∪ K(s')|` replaces the size of `K(s) ∩ K(s')` in the Jaccard index
`J(K(s), K(s'))` by the size `s ⊛ s'` of a maximum colinear matching of equal `k`-mers
(`MetaMathlibExt.OrderedJaccard.colinearMatchSize` of the `k`-mer lists).

Two paralogs arise by copying one ancestral sequence `a` and then mutating each copy on its own.
Here a copy is `applyAll es a` for a mutation history `es`, a list of single-letter
substitutions, insertions and deletions (`PointEdit`), and `trace es p` follows position `p` of
`a` through the history; it is `none` once an edit deletes that position.

## Main results

* `trace_lt_trace`: a mutation history keeps the surviving ancestral positions in order.
* `isColinear_matchPairs_kmers`: when the `k`-mer lists of both copies have no repeated entry and
  every shared `k`-mer is an unmutated copy of one ancestral `k`-mer in both copies
  (`SharedKmersUnmutated`), all pairs of positions of equal `k`-mers are colinear.
* `orderedKmerMatch_eq_card_inter`, `orderedKmerJaccard_eq_jaccardIndex` (Lemma 1 of the source):
  under the same hypotheses `s ⊛ s' = |K(s) ∩ K(s')|` and `Ĵ(s, s') = J(K(s), K(s'))`.
* `scan_kmers_eq_orderedKmerMatch`: under the same hypotheses the two-pointer scan
  `MetaMathlibExt.OrderedJaccard.scan` of the two `k`-mer lists returns `s ⊛ s'` in at most
  `|s| + |s'| + 2` steps.

The edit error, the alignment length and the definition of a segmental duplication (Definition 1
of the source) are not formalized here.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, doi:10.1186/s13015-022-00210-2, Methods, sections "SD error model" and "Putative SD
detection", Lemma 1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ParalogKmerJaccard

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open MetaMathlibExt.OrderedJaccard

variable {α : Type*}

/-- **Single-letter mutation event.** A point edit of a sequence over `α` substitutes the letter
at position `i` by `a`, inserts `a` at position `i`, or deletes the letter at position `i`;
positions start at `0`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Preliminaries" (substitutions, insertions and deletions at the single nucleotide
level) and "SD error model". -/
inductive PointEdit (α : Type*) where
  /-- **Substitution event.** Replace the letter at position `i` by `a`.

  Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
  duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022),
  article 4, Methods, "Preliminaries" and "SD error model". -/
  | substitute (i : ℕ) (a : α)
  /-- **Insertion event.** Insert the letter `a` at position `i`.

  Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
  duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022),
  article 4, Methods, "Preliminaries" and "SD error model". -/
  | insert (i : ℕ) (a : α)
  /-- **Deletion event.** Delete the letter at position `i`.

  Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
  duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022),
  article 4, Methods, "Preliminaries" and "SD error model". -/
  | delete (i : ℕ)

namespace PointEdit

/-- **Applying a point edit.** `e.apply s` is `s.set i a` for `substitute i a`,
`s.insertIdx i a` for `insert i a` and `s.eraseIdx i` for `delete i`. Lean's list operations
leave `s` unchanged when the position is out of range: `i ≥ s.length` for a substitution or a
deletion, and `i > s.length` for an insertion.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Preliminaries" and "SD error model". -/
def apply : PointEdit α → List α → List α
  | substitute i a, s => s.set i a
  | insert i a, s => s.insertIdx i a
  | delete i, s => s.eraseIdx i

/-- **Position map of a point edit.** `e.track p` follows position `p` through the edit `e`. For
`substitute i a` it is `some p`. For `insert i a` it is `some p` if `p < i` and `some (p + 1)`
otherwise. For `delete i` it is `some p` if `p < i`, `none` if `p = i` and `some (p - 1)` if
`p > i`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Preliminaries" and "SD error model". -/
def track : PointEdit α → ℕ → Option ℕ
  | substitute _ _, p => some p
  | insert i _, p => if p < i then some p else some (p + 1)
  | delete i, p => if p < i then some p else if p = i then none else some (p - 1)

/-- **A point edit moves letters along its position map.** For a point edit `e`, a sequence `s`
and positions `p` and `q` with `e.track p = some q`, such that `e` is not a substitution at
position `p`, the edited sequence has at `q` the letter that `s` has at `p`:
`(e.apply s)[q]? = s[p]?`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Preliminaries" and "SD error model". -/
theorem getElem?_apply_of_track (e : PointEdit α) (s : List α) {p q : ℕ}
    (h : e.track p = some q) (hsub : ∀ a, e ≠ substitute p a) : (e.apply s)[q]? = s[p]? := by
  cases e with
  | substitute i a =>
    simp only [track, Option.some.injEq] at h
    subst h
    have hi : i ≠ p := fun hi => hsub a (by rw [hi])
    simp only [apply]
    exact List.getElem?_set_ne hi
  | insert i a =>
    simp only [track] at h
    simp only [apply]
    split_ifs at h with hpi
    · cases h
      exact List.getElem?_insertIdx_of_lt hpi
    · cases h
      rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel]
  | delete i =>
    simp only [track] at h
    simp only [apply]
    split_ifs at h with hpi hpi'
    · cases h
      exact List.getElem?_eraseIdx_of_lt hpi
    · cases h
      rw [List.getElem?_eraseIdx_of_ge (by omega), Nat.sub_add_cancel (by omega)]

/-- **A point edit keeps positions in order.** For a point edit `e` and positions `p < p'` with
`e.track p = some q` and `e.track p' = some q'`, we have `q < q'`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1 (no cross-over after the copy event). -/
theorem track_lt_track (e : PointEdit α) {p p' q q' : ℕ} (hp : p < p')
    (hq : e.track p = some q) (hq' : e.track p' = some q') : q < q' := by
  cases e with
  | substitute i a =>
    simp only [track, Option.some.injEq] at hq hq'
    omega
  | insert i a =>
    simp only [track] at hq hq'
    split_ifs at hq hq' <;> cases hq <;> cases hq' <;> omega
  | delete i =>
    simp only [track] at hq hq'
    split_ifs at hq hq' <;> cases hq <;> cases hq' <;> omega

end PointEdit

/-- **Applying a mutation history.** `applyAll es s` applies the point edits of `es` to `s` from
first to last: `applyAll [] s = s` and `applyAll (e :: es) s = applyAll es (e.apply s)`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "SD error model" (paralogs mutated independently after the copy event). -/
def applyAll : List (PointEdit α) → List α → List α
  | [], s => s
  | e :: es, s => applyAll es (e.apply s)

/-- **Descendant position under a mutation history.** `trace es p` follows position `p` through
the edits of `es` from first to last: `trace [] p = some p` and
`trace (e :: es) p = (e.track p).bind (trace es)`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "SD error model" and "Putative SD detection", proof of Lemma 1. -/
def trace : List (PointEdit α) → ℕ → Option ℕ
  | [], p => some p
  | e :: es, p => (e.track p).bind (trace es)

/-- **A mutation history keeps surviving ancestral positions in order.** For a mutation history
`es` and positions `p < p'` with `trace es p = some q` and `trace es p' = some q'`, we have
`q < q'`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1 (no cross-over after the copy event). -/
theorem trace_lt_trace (es : List (PointEdit α)) {p p' q q' : ℕ} (hp : p < p')
    (hq : trace es p = some q) (hq' : trace es p' = some q') : q < q' := by
  induction es generalizing p p' with
  | nil =>
    simp only [trace, Option.some.injEq] at hq hq'
    omega
  | cons e es ih =>
    simp only [trace] at hq hq'
    cases h : e.track p with
    | none => simp [h] at hq
    | some r =>
      cases h' : e.track p' with
      | none => simp [h'] at hq'
      | some r' =>
        rw [h, Option.bind_some] at hq
        rw [h', Option.bind_some] at hq'
        exact ih (e.track_lt_track hp h h') hq hq'

private theorem eq_of_getElem?_eq_some {β : Type*} {l : List β} (hl : l.Nodup) {i j : ℕ}
    {w : β} (hi : l[i]? = some w) (hj : l[j]? = some w) : i = j := by
  obtain ⟨hi', hiw⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', hjw⟩ := List.getElem?_eq_some_iff.1 hj
  exact (hl.getElem_inj_iff).1 (hiw.trans hjw.symm)

private theorem eq_zero_of_nodup_kmers_zero {l : List α} (h : (kmers 0 l).Nodup) {i : ℕ}
    (hi : i < (kmers 0 l).length) : i = 0 := by
  by_contra hne
  have h0 : 0 < (kmers 0 l).length := by omega
  have := (h.getElem_inj_iff (i := 0) (j := i) (hi := h0) (hj := hi)).1 (by simp [kmers])
  omega

variable [DecidableEq α]

/-- **k-mer set of a string.** `kmerSet k s` is the set `K(s)` of the entries of `kmers k s`,
the length-`k` windows `(s.drop i).take k` of `s` with `i + k ≤ s.length`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Preliminaries" (the `k`-mer set `K(s)`). -/
def kmerSet (k : ℕ) (s : List α) : Finset (List α) :=
  (kmers k s).toFinset

/-- **Size of a maximum colinear k-mer matching.** `orderedKmerMatch k s s'` is
`colinearMatchSize (kmers k s) (kmers k s')`, the quantity `s ⊛ s'` of the source; entry `i` of
`kmers k s` is the `k`-mer `(s.drop i).take k` that starts at position `i` of `s`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (colinear `k`-mer matching and the operation `⊛`). -/
def orderedKmerMatch (k : ℕ) (s s' : List α) : ℕ :=
  colinearMatchSize (kmers k s) (kmers k s')

/-- **Ordered k-mer Jaccard index.** For strings `s` and `s'`,
`orderedKmerJaccard k s s' = orderedKmerMatch k s s' / |kmerSet k s ∪ kmerSet k s'|`, that is
`Ĵ(s, s') = (s ⊛ s') / |K(s) ∪ K(s')|`, as a real number. Lean's division by zero gives `0` when
both `k`-mer sets are empty.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (ordered Jaccard index `Ĵ`). -/
noncomputable def orderedKmerJaccard (k : ℕ) (s s' : List α) : ℝ :=
  (orderedKmerMatch k s s' : ℝ) / (kmerSet k s ∪ kmerSet k s').card

/-- **Shared k-mers are unmutated ancestral copies.** For an ancestral sequence `a` and mutation
histories `e₁` and `e₂` of its two copies `s₁ = applyAll e₁ a` and `s₂ = applyAll e₂ a`, every
`k`-mer `w ∈ kmerSet k s₁ ∩ kmerSet k s₂` occurs at a position `i` of `s₁` and a position `j` of
`s₂` that descend from one position `p` of `a` carrying `w`:
`(kmers k s₁)[i]? = some w`, `(kmers k s₂)[j]? = some w`, `(kmers k a)[p]? = some w`, and
`trace e₁ (p + t) = some (i + t)` and `trace e₂ (p + t) = some (j + t)` for every `t < k`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", Lemma 1 (shared `k`-mers were shared before any
mutation). -/
def SharedKmersUnmutated (k : ℕ) (a : List α) (e₁ e₂ : List (PointEdit α)) : Prop :=
  ∀ w ∈ kmerSet k (applyAll e₁ a) ∩ kmerSet k (applyAll e₂ a),
    ∃ i j p, (kmers k (applyAll e₁ a))[i]? = some w ∧ (kmers k (applyAll e₂ a))[j]? = some w ∧
      (kmers k a)[p]? = some w ∧
      ∀ t < k, trace e₁ (p + t) = some (i + t) ∧ trace e₂ (p + t) = some (j + t)

/-- **Shared k-mers of paralogs are matched colinearly.** Let `a` be an ancestral sequence and
`e₁`, `e₂` mutation histories of its two copies `s₁ = applyAll e₁ a` and `s₂ = applyAll e₂ a`.
Suppose that the `k`-mer lists `kmers k s₁` and `kmers k s₂` have no repeated entry and that
every shared `k`-mer is an unmutated copy of one ancestral `k`-mer in both copies
(`SharedKmersUnmutated k a e₁ e₂`). Then the set of all index pairs of equal `k`-mers,
`matchPairs (kmers k s₁) (kmers k s₂)`, is colinear.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1. -/
theorem isColinear_matchPairs_kmers {k : ℕ} {a : List α} {e₁ e₂ : List (PointEdit α)}
    (h₁ : (kmers k (applyAll e₁ a)).Nodup) (h₂ : (kmers k (applyAll e₂ a)).Nodup)
    (hshared : SharedKmersUnmutated k a e₁ e₂) :
    IsColinear (matchPairs (kmers k (applyAll e₁ a)) (kmers k (applyAll e₂ a))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro x hx y hy
    obtain ⟨hx₁, hx₂, -⟩ := mem_matchPairs.1 hx
    obtain ⟨hy₁, hy₂, -⟩ := mem_matchPairs.1 hy
    rw [eq_zero_of_nodup_kmers_zero h₁ hx₁, eq_zero_of_nodup_kmers_zero h₁ hy₁,
      eq_zero_of_nodup_kmers_zero h₂ hx₂, eq_zero_of_nodup_kmers_zero h₂ hy₂]
  · have key : ∀ x ∈ matchPairs (kmers k (applyAll e₁ a)) (kmers k (applyAll e₂ a)),
        ∃ r, trace e₁ r = some x.1 ∧ trace e₂ r = some x.2 := by
      intro x hx
      obtain ⟨hx₁, hx₂, hx⟩ := mem_matchPairs.1 hx
      have hw : (kmers k (applyAll e₁ a))[x.1] ∈
          kmerSet k (applyAll e₁ a) ∩ kmerSet k (applyAll e₂ a) := by
        refine Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _), ?_⟩
        rw [hx]
        exact List.mem_toFinset.2 (List.getElem_mem _)
      obtain ⟨i, j, r, hi, hj, -, htr⟩ := hshared _ hw
      have hi' : i = x.1 := eq_of_getElem?_eq_some h₁ hi (List.getElem?_eq_getElem hx₁)
      have hj' : j = x.2 :=
        eq_of_getElem?_eq_some h₂ hj (by rw [List.getElem?_eq_getElem hx₂, ← hx])
      obtain ⟨t₁, t₂⟩ := htr 0 hk
      rw [Nat.add_zero, Nat.add_zero, hi'] at t₁
      rw [Nat.add_zero, Nat.add_zero, hj'] at t₂
      exact ⟨r, t₁, t₂⟩
    intro x hx y hy
    obtain ⟨r, hr₁, hr₂⟩ := key x hx
    obtain ⟨r', hr₁', hr₂'⟩ := key y hy
    rcases lt_trichotomy r r' with h | rfl | h
    · exact iff_of_true (trace_lt_trace e₁ h hr₁ hr₁') (trace_lt_trace e₂ h hr₂ hr₂')
    · rw [hr₁, Option.some.injEq] at hr₁'
      rw [hr₂, Option.some.injEq] at hr₂'
      rw [hr₁', hr₂']
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · have := trace_lt_trace e₁ h hr₁' hr₁
      have := trace_lt_trace e₂ h hr₂' hr₂
      exact iff_of_false (by omega) (by omega)

/-- **The maximum colinear k-mer matching of paralogs counts their shared k-mers.** Let `a` be
an ancestral sequence and `e₁`, `e₂` mutation histories of its two copies
`s₁ = applyAll e₁ a` and `s₂ = applyAll e₂ a`. Suppose that the `k`-mer lists `kmers k s₁` and
`kmers k s₂` have no repeated entry and that every shared `k`-mer is an unmutated copy of one
ancestral `k`-mer in both copies (`SharedKmersUnmutated k a e₁ e₂`). Then
`s₁ ⊛ s₂ = |K(s₁) ∩ K(s₂)|`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1. -/
theorem orderedKmerMatch_eq_card_inter {k : ℕ} {a : List α} {e₁ e₂ : List (PointEdit α)}
    (h₁ : (kmers k (applyAll e₁ a)).Nodup) (h₂ : (kmers k (applyAll e₂ a)).Nodup)
    (hshared : SharedKmersUnmutated k a e₁ e₂) :
    orderedKmerMatch k (applyAll e₁ a) (applyAll e₂ a) =
      (kmerSet k (applyAll e₁ a) ∩ kmerSet k (applyAll e₂ a)).card :=
  colinearMatchSize_eq_card_inter h₁ (isColinear_matchPairs_kmers h₁ h₂ hshared)

/-- **Ordered Jaccard index equals the k-mer Jaccard index for paralogs.** Let `a` be an
ancestral sequence and `e₁`, `e₂` mutation histories of its two copies `s₁ = applyAll e₁ a` and
`s₂ = applyAll e₂ a`. Suppose that the `k`-mer lists `kmers k s₁` and `kmers k s₂` have no
repeated entry and that every shared `k`-mer is an unmutated copy of one ancestral `k`-mer in
both copies (`SharedKmersUnmutated k a e₁ e₂`). Then
`Ĵ(s₁, s₂) = J(K(s₁), K(s₂)) = |K(s₁) ∩ K(s₂)| / |K(s₁) ∪ K(s₂)|`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", Lemma 1. -/
theorem orderedKmerJaccard_eq_jaccardIndex {k : ℕ} {a : List α} {e₁ e₂ : List (PointEdit α)}
    (h₁ : (kmers k (applyAll e₁ a)).Nodup) (h₂ : (kmers k (applyAll e₂ a)).Nodup)
    (hshared : SharedKmersUnmutated k a e₁ e₂) :
    orderedKmerJaccard k (applyAll e₁ a) (applyAll e₂ a) =
      jaccardIndex (kmerSet k (applyAll e₁ a)) (kmerSet k (applyAll e₂ a)) := by
  rw [orderedKmerJaccard, jaccardIndex, orderedKmerMatch_eq_card_inter h₁ h₂ hshared]

/-- **A linear scan computes the colinear k-mer matching of paralogs.** Let `a` be an ancestral
sequence and `e₁`, `e₂` mutation histories of its two copies `s₁ = applyAll e₁ a` and
`s₂ = applyAll e₂ a`. Suppose that the `k`-mer lists `kmers k s₁` and `kmers k s₂` have no
repeated entry and that every shared `k`-mer is an unmutated copy of one ancestral `k`-mer in
both copies (`SharedKmersUnmutated k a e₁ e₂`). Then the two-pointer scan of the two `k`-mer
lists returns `s₁ ⊛ s₂`, and it takes at most `s₁.length + s₂.length + 2` steps.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (computing `s ⊛ s'` in linear time by a simple scan, after
Lemma 1). -/
theorem scan_kmers_eq_orderedKmerMatch {k : ℕ} {a : List α} {e₁ e₂ : List (PointEdit α)}
    (h₁ : (kmers k (applyAll e₁ a)).Nodup) (h₂ : (kmers k (applyAll e₂ a)).Nodup)
    (hshared : SharedKmersUnmutated k a e₁ e₂) :
    scan (kmers k (applyAll e₁ a)) (kmers k (applyAll e₂ a)) =
        orderedKmerMatch k (applyAll e₁ a) (applyAll e₂ a) ∧
      scanSteps (kmers k (applyAll e₁ a)) (kmers k (applyAll e₂ a)) ≤
        (applyAll e₁ a).length + (applyAll e₂ a).length + 2 := by
  refine ⟨scan_eq_colinearMatchSize h₁ h₂ (isColinear_matchPairs_kmers h₁ h₂ hshared), ?_⟩
  refine (scanSteps_le _ _).trans ?_
  simp only [kmers, List.length_map, List.length_range]
  omega

end Domains.Biology.ComputationalBiology.ParalogKmerJaccard
