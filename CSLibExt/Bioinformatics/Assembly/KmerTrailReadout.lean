/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import CSLibExt.Bioinformatics.Assembly.KmerTextRepresentation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Text readout of de Bruijn trail covers

A trail is stored as a nonempty list of actual `k`-mer arc labels, rather than just a list of
vertices. In a cover the flattened list has the input multiset, so repeated labels represent
separate occurrences. The readout preserves duplicates as a list of words. A distinct readout
also gives a text representation in the set model.

Source: H. Z. Q. Chen, S. Kitaev, X. Lang, A. Pyatkin, and R. Tang, *Efficient k-mer dataset
compression using Eulerian covers of de Bruijn graphs and BWT*, RAIRO Theor. Inform. Appl. 59
(2025), 20, https://doi.org/10.1051/ita/2025020, §§2.3–2.5 and §3.3 (Algorithm 3, readout of
original arcs). The occurrence-list model and the `k = 1` extension using arc labels are
introduced here. This module does not find or Eulerize a minimum cover.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Assembly.KmerTrailReadout

open DeBruijn (kmers kmerEdge spell)
open KmerTextRepresentation (IsTextRepresentation weight weight_spec)

variable {α : Type*}

/-- A cover of the occurrences of a `k`-mer multiset `M` is a list of nonempty trails. Each trail
is a list of length-`k` labels whose consecutive suffix and prefix vertices agree. The flattened
labels have multiset `M`, retaining repeated labels for separate arc occurrences.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §§2.3–2.4; occurrence-list
representation introduced here. -/
def IsTrailCover (k : ℕ) (M : Multiset (List α)) (trails : List (List (List α))) : Prop :=
  (∀ t ∈ trails, t ≠ [] ∧ (∀ a ∈ t, a.length = k) ∧
    t.IsChain (fun a b => (kmerEdge a).2 = (kmerEdge b).1)) ∧
  (trails.flatten : Multiset (List α)) = M

/-- A list of words represents a `k`-mer multiset `M` if every word has length at least `k`
and the `k`-mer windows of the words, counting all occurrences, have multiset `M`.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §2.4 and Algorithm 3;
the list form is introduced here. -/
def IsWordList (k : ℕ) (M : Multiset (List α)) (words : List (List α)) : Prop :=
  (∀ w ∈ words, k ≤ w.length) ∧ (words.flatMap (kmers k) : Multiset (List α)) = M

/-- Spell each trail from its `k`-mer arc labels in order, producing one word per trail in the
same order. Equal words are kept as separate list entries.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §§2.4, 3.3 and Algorithm 3;
this arc-label readout also handles `k = 1`, where vertex labels alone are empty. -/
def readout (trails : List (List (List α))) : List (List α) := trails.map spell

private theorem trail_of_kmers {k : ℕ} (hk : 0 < k) (w : List α) (hw : k ≤ w.length) :
    kmers k w ≠ [] ∧ (∀ a ∈ kmers k w, a.length = k) ∧
      (kmers k w).IsChain (fun a b => (kmerEdge a).2 = (kmerEdge b).1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrArg List.length h
    simp only [kmers, List.length_map, List.length_range, List.length_nil] at he
    omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    simp only [List.length_take, List.length_drop]
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hz := DeBruijn.zip_tail_kmers (k + 1) (by omega) w
    simp only [Nat.add_sub_cancel] at hz
    have hlen : i < ((kmers k w).zip (kmers k w).tail).length := by
      simp only [List.length_zip, List.length_tail]
      omega
    have e := List.getElem_of_eq hz hlen
    simp only [List.getElem_zip, List.getElem_tail, DeBruijn.deBruijnEdges, List.getElem_map,
      kmerEdge, Prod.mk.injEq] at e
    simp only [kmerEdge]
    rw [e.1, e.2, List.tail_dropLast]

/-- If `0 < k` and `trails` cover the occurrences of `M`, their readout represents `M` as a
word list. Taking the ordered `k`-mers of each resulting word in turn recovers `trails` exactly.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §§2.3–2.4 and §3.3;
round trip and multiplicity preservation in the arc-label model are proved here. -/
theorem readout_spec {k : ℕ} {M : Multiset (List α)} {trails : List (List (List α))}
    (hk : 0 < k) (h : IsTrailCover k M trails) :
    IsWordList k M (readout trails) ∧ (readout trails).map (kmers k) = trails := by
  have perTrail (t : List (List α)) (ht : t ∈ trails) :=
    CompactedDeBruijn.kmers_spell_of_isChain k hk t (h.1 t ht).1 (h.1 t ht).2.1 (h.1 t ht).2.2
  have hre : (readout trails).map (kmers k) = trails := by
    rw [readout, List.map_map]
    conv_rhs => rw [← List.map_id trails]
    exact List.map_congr_left fun t ht => (perTrail t ht).1
  refine ⟨⟨?_, ?_⟩, hre⟩
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have hlen := (perTrail t ht).2
    have htpos := List.length_pos_iff.2 (h.1 t ht).1
    omega
  · rw [List.flatMap_def, hre]
    exact h.2

/-- If `0 < k`, the lists of ordered `k`-mers of a word-list representation of `M` form a trail
cover of `M`. Its readout recovers the original word list, including order and duplicates.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §§2.3–2.4; this converse in the
arc-label model is proved here. -/
theorem cover_of_wordList {k : ℕ} {M : Multiset (List α)} {words : List (List α)}
    (hk : 0 < k) (h : IsWordList k M words) :
    IsTrailCover k M (words.map (kmers k)) ∧ readout (words.map (kmers k)) = words := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    exact trail_of_kmers hk w (h.1 w hw)
  · rw [← List.flatMap_def]
    exact h.2
  · rw [readout, List.map_map]
    conv_rhs => rw [← List.map_id words]
    apply List.map_congr_left
    intro w hw
    simpa only [Function.comp_apply, id_eq, Nat.add_sub_cancel] using
      DeBruijn.spell_kmers (k + 1) (by omega) w (by simpa using h.1 w hw)

private theorem coe_flatMap_kmers (k : ℕ) (words : List (List α)) :
    (words.flatMap (kmers k) : Multiset (List α)) =
      (words.map (fun w => (kmers k w : Multiset (List α)))).sum := by
  induction words with
  | nil => rfl
  | cons w words ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons,
      ← Multiset.coe_add, ih]

private theorem wordList_toFinset [DecidableEq α] {k : ℕ} {M : Multiset (List α)}
    {words : List (List α)} (hn : words.Nodup) :
    IsWordList k M words ↔ IsTextRepresentation k M words.toFinset := by
  have eqSum : (∑ w ∈ words.toFinset, (kmers k w : Multiset (List α))) =
      (words.map (fun w => (kmers k w : Multiset (List α)))).sum := by
    rw [List.sum_toFinset _ hn]
  simp only [IsWordList, IsTextRepresentation, List.mem_toFinset, coe_flatMap_kmers, eqSum]

/-- For `0 < k`, a trail cover of `M` whose readout words are pairwise distinct yields a set text
representation of `M` with cardinality equal to the number of trails.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §§2.4–2.5 and §3.3; the
no-duplicate condition for passing from a list to a set is made explicit here. -/
theorem readout_toFinset_spec [DecidableEq α] {k : ℕ} {M : Multiset (List α)}
    {trails : List (List (List α))} (hk : 0 < k) (h : IsTrailCover k M trails)
    (hn : (readout trails).Nodup) :
    IsTextRepresentation k M (readout trails).toFinset ∧ (readout trails).toFinset.card =
      trails.length := by
  refine ⟨(wordList_toFinset hn).1 (readout_spec hk h).1, ?_⟩
  rw [List.toFinset_card_of_nodup hn]
  simp [readout]

/-- If `0 < k` and `W` is a set text representation of `M`, taking the ordered `k`-mers of each
word in `W.toList` gives a trail cover of `M`. Its readout is exactly `W.toList`.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, §§2.3–2.5; this converse for
finite sets in the arc-label model is proved here. -/
theorem cover_of_textRepresentation {k : ℕ} {M : Multiset (List α)}
    {W : Finset (List α)} (hk : 0 < k) (h : IsTextRepresentation k M W) :
    IsTrailCover k M (W.toList.map (kmers k)) ∧
      readout (W.toList.map (kmers k)) = W.toList := by
  classical
  apply cover_of_wordList hk
  apply (wordList_toFinset W.nodup_toList).2
  simpa only [Finset.toList_toFinset] using h

/-- For `0 < k`, the distinct readout of a trail cover of `M` has least weight among set text
representations of `M` if and only if the cover has the fewest trails among covers of `M`
with distinct readouts.

Source: Chen et al., RAIRO Theor. Inform. Appl. 59 (2025), 20, Theorem 2.2 and §3.3; the
correspondence with the family of distinct-readout covers is proved here. -/
theorem readout_minWeight_iff [DecidableEq α] {k : ℕ} {M : Multiset (List α)}
    {trails : List (List (List α))} (hk : 0 < k) (h : IsTrailCover k M trails)
    (hn : (readout trails).Nodup) :
    (∀ W, IsTextRepresentation k M W → weight (readout trails).toFinset ≤ weight W) ↔
      ∀ other, IsTrailCover k M other → (readout other).Nodup →
        trails.length ≤ other.length := by
  let W := (readout trails).toFinset
  obtain ⟨hW, hcard⟩ := readout_toFinset_spec hk h hn
  have hcriterion :
      (∀ V, IsTextRepresentation k M V → weight W ≤ weight V) ↔
        ∀ V, IsTextRepresentation k M V → W.card ≤ V.card := by
    have he := Set.ext_iff.mp (weight_spec hk M).2.1 W
    exact ⟨fun hw => (he.mp ⟨hW, hw⟩).2, fun hc => (he.mpr ⟨hW, hc⟩).2⟩
  change (∀ V, IsTextRepresentation k M V → weight W ≤ weight V) ↔ _
  rw [hcriterion]
  constructor
  · intro hmin other ho hon
    obtain ⟨hO, hOcard⟩ := readout_toFinset_spec hk ho hon
    simpa only [W, hcard, hOcard] using hmin _ hO
  · intro hmin V hV
    obtain ⟨hc, hr⟩ := cover_of_textRepresentation hk hV
    have hd : (readout (V.toList.map (kmers k))).Nodup := by
      rw [hr]
      exact V.nodup_toList
    have hl := hmin _ hc hd
    simpa only [W, hcard, List.length_map, Finset.length_toList] using hl

end Cslib.Bioinformatics.Assembly.KmerTrailReadout
