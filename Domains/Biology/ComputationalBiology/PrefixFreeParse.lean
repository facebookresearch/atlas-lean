/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.PrefixFreeParse
import CSLibExt.Bioinformatics.Indexing.PrefixFreeParseOrder

/-!
# Scanning a genomic text for its prefix-free parse

Use `Fin 4` for A, C, G, T, in that order. The generic prefix-free parse specifies its dictionary
by testing substrings and its ranks by searching for dictionary entries at every position. Here a
single right-to-left scan of the bases emits the phrase occurrences in text order. In particular,
the single start marker is not a window of `w` start markers. Ranks are assigned only after the
scan, using the distinct phrases it emitted; no running-time or workspace bound is asserted.

Source: Boucher, Gagie, Kuhnle, Langmead, Manzini and Mun, *Prefix-free parsing for building big
BWTs*, Algorithms for Molecular Biology 14 (2019), 13, “Theory of prefix free parsing”, Lemmas 1–5.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.PrefixFreeParse

open Cslib.Bioinformatics.Indexing.PrefixFreeParse
open Cslib.Bioinformatics.Indexing.PrefixFreeParse.Sym
open Cslib.Algorithms.Lean.SuffixArray

private abbrev Word := List (Sym (Fin 4))

/-- Order the marked DNA alphabet as `# < ⊣ < A < C < G < T`, with bases encoded as `0,1,2,3`.
Boucher et al., “Theory of prefix free parsing”, require both sentinels below all letters;
the order between sentinels and this numbering of the bases are conventions chosen here. -/
scoped instance symbolOrder : LinearOrder (Sym (Fin 4)) := by
  let code : Sym (Fin 4) → ℕ
    | start => 0
    | stop => 1
    | letter a => a.val + 2
  refine LinearOrder.lift' code ?_
  intro x y h
  cases x <;> cases y <;> simp_all [code, Fin.val_inj]

private abbrev scanned (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (u : List (Fin 4)) :=
  Cslib.Bioinformatics.Indexing.PrefixFreeParseOrder.scan w
    (fun m => decide (m ∈ triggers w E)) (List.replicate w stop) (u.map letter)

/-- Scan a DNA sequence from its right end with terminal buffer `⊣^w`. After prepending a base,
emit the whole buffer if its first `w` symbols form a trigger and retain just those symbols;
otherwise retain the whole buffer. Prepend `#` to the final buffer and put it first in the list.
The trigger set on marked words is `E ∪ {#, ⊣^w}`. This scan realizes the phrase convention of
Boucher et al., “Theory of prefix free parsing”; the right-to-left construction is given here. -/
def phraseOccurrences (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) : List (List (Sym (Fin 4))) :=
  let z := T.foldr (fun a (z : List (Sym (Fin 4)) × List (List (Sym (Fin 4)))) =>
    let d := letter a :: z.1
    let window := d.take w
    if window ∈ triggers w E then (window, d :: z.2) else (d, z.2))
    (List.replicate w stop, [])
  (start :: z.1) :: z.2

/-- From the scanned DNA phrases form their finite set and replace each occurrence in order by
its zero-based index in the lexicographically sorted set, retaining repetitions. Source: Boucher
et al., “Theory of prefix free parsing”, definitions of the dictionary and rank parse; using the
occurrence scan for both outputs is the implementation given here. -/
def dictionaryAndParse (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) : Finset (List (Sym (Fin 4))) × List ℕ :=
  let ps := phraseOccurrences w E T
  let D := ps.toFinset
  (D, ps.map D.sort.idxOf)

private theorem scanned_cons (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (a : Fin 4) (u : List (Fin 4)) :
    scanned w E (a :: u) =
      let z := scanned w E u
      let d := letter a :: z.1
      if d.take w ∈ triggers w E then (d.take w, d :: z.2) else (d, z.2) := by
  simp [scanned, Cslib.Bioinformatics.Indexing.PrefixFreeParseOrder.scan]

-- Fuse the lift of the DNA alphabet into the scan, rather than allocating a second input text.
private theorem phraseOccurrences_eq_scanned (w : ℕ) (E : Set (List (Fin 4)))
    [DecidablePred (· ∈ E)] (T : List (Fin 4)) :
    phraseOccurrences w E T = (start :: (scanned w E T).1) :: (scanned w E T).2 := by
  unfold phraseOccurrences
  apply congrArg (fun z : Word × List Word => (start :: z.1) :: z.2)
  induction T with
  | nil => rfl
  | cons a T ih => rw [List.foldr_cons, ih, scanned_cons]

private def occurrenceAt (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) (i : ℕ) : Option Word :=
  (dictionary w E T).sort.find? fun d => d <+: (padded w T).drop i

private theorem occurrenceAt_eq_some {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    {T : List (Fin 4)} {i : ℕ} {d : Word} (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    occurrenceAt w E T i = some d ↔ d ∈ dictionary w E T ∧ d <+: (padded w T).drop i := by
  unfold occurrenceAt
  generalize h : (dictionary w E T).sort.find? _ = o
  cases o with
  | none =>
    rw [List.find?_eq_none] at h
    constructor
    · intro he
      cases he
    · rintro ⟨hd, hp⟩
      exact (h d ((Finset.mem_sort _).mpr hd) (by simpa using hp)).elim
  | some b =>
    have hb := (Finset.mem_sort _).mp (List.mem_of_find?_eq_some h)
    have hp : b <+: (padded w T).drop i := by simpa using List.find?_some h
    constructor
    · rintro ⟨⟩
      exact ⟨hb, hp⟩
    · rintro ⟨hd, hpre⟩
      exact congrArg some (eq_of_prefix_of_mem_dictionary hw hE hb hd hp hpre)

private theorem no_occurrence {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    {T : List (Fin 4)} {i : ℕ} (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    (h : ¬ IsCut w E T i ∨ T.length < i) : occurrenceAt w E T i = none := by
  cases ho : occurrenceAt w E T i with
  | none => rfl
  | some d =>
    obtain ⟨hd, hp⟩ := (occurrenceAt_eq_some hw hE).mp ho
    obtain ⟨hi, k, hik, _, hk, _⟩ := isCut_of_prefix_of_mem_dictionary hw hE hd hp
    have := hk.le hw hE
    rcases h with hn | hn
    · exact (hn hi).elim
    · omega

-- The buffer extends through the first cut at or after i. A cut at i shortens the buffer but
-- emits the old, longer word; thus two matching windows one base apart are never coalesced.
private def FirstCut (w : ℕ) (E : Set (List (Fin 4))) (T : List (Fin 4))
    (i : ℕ) (f : Word) : Prop :=
  ∃ k, i ≤ k ∧ IsCut w E T k ∧ (∀ q, i ≤ q → q < k → ¬ IsCut w E T q) ∧
    f = ((padded w T).drop i).take (k + w - i)

private theorem scanned_spec {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    {T : List (Fin 4)} (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) (u : List (Fin 4))
    (i : ℕ) (hi : 0 < i) (hn : i + u.length = T.length + 1)
    (hu : (padded w T).drop i = u.map letter ++ List.replicate w stop) :
    FirstCut w E T i (scanned w E u).1 ∧
      (scanned w E u).2 = (List.range' i u.length).filterMap (occurrenceAt w E T) := by
  induction u generalizing i with
  | nil =>
    have he : i = T.length + 1 := by simpa using hn
    subst i
    refine ⟨⟨_, le_rfl, isCut_end, fun q h₁ h₂ => (by omega), ?_⟩, rfl⟩
    simp [scanned, Cslib.Bioinformatics.Indexing.PrefixFreeParseOrder.scan, hu]
  | cons a u ih =>
    have htail : (padded w T).drop (i + 1) = u.map letter ++ List.replicate w stop := by
      simpa [List.tail_drop] using congrArg List.tail hu
    obtain ⟨⟨k, hik, hk, hfirst, hf⟩, hrest⟩ :=
      ih (i + 1) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn) htail
    set d := letter a :: (scanned w E u).1 with hdword
    have hd : d = ((padded w T).drop i).take (k + w - i) := by
      rw [hu, show k + w - i = (k + w - (i + 1)) + 1 by omega]
      simp [d, hf, htail]
    have hpre : d <+: (padded w T).drop i := hd ▸ List.take_prefix _ _
    have hwin : d.take w = ((padded w T).drop i).take w := by
      rw [hd, List.take_take, Nat.min_eq_left (by omega)]
    have hcut : d.take w ∈ triggers w E ↔ IsCut w E T i := by
      rw [hwin]
      exact ⟨isCut_of_window, fun h => (h.window hw hE hi).1⟩
    rw [scanned_cons]
    simp only [← hdword]
    by_cases hc : IsCut w E T i
    · have hm : d ∈ dictionary w E T := (mem_dictionary_iff hw hE).mpr
        ⟨i, k, hc, by omega, hk, fun q hq => hfirst q (by omega), hd⟩
      have ho := (occurrenceAt_eq_some hw hE).mpr ⟨hm, hpre⟩
      simp only [hcut.mpr hc, ite_true, List.length_cons, List.range'_succ, List.filterMap_cons,
        ho, hrest, and_true]
      exact ⟨i, le_rfl, hc, fun q h₁ h₂ => (by omega), by simpa using hwin⟩
    · have hmiss := no_occurrence hw hE (Or.inl hc)
      have hneg := mt hcut.mp hc
      simp only [hneg, ite_false, List.length_cons, List.range'_succ, List.filterMap_cons,
        hmiss, hrest, and_true]
      refine ⟨k, by omega, hk, ?_, hd⟩
      intro q hq hqk
      rcases hq.eq_or_lt with rfl | hlt
      · exact hc
      · exact hfirst q (by omega) hqk

private theorem occurrences_eq {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    phraseOccurrences w E T = (List.range (padded w T).length).filterMap (occurrenceAt w E T) := by
  obtain ⟨⟨k, hk₁, hk, hfirst, hf⟩, hr⟩ :=
    scanned_spec (T := T) hw hE T 1 (by decide) (by omega) rfl
  let d := start :: (scanned w E T).1
  have hd : d = ((padded w T).drop 0).take (k + w - 0) := by
    simp only [List.drop_zero, Nat.sub_zero]
    rw [show k + w = (k + w - 1) + 1 by omega]
    change start :: (scanned w E T).1 = start :: _
    exact congrArg (start :: ·) hf
  have hm : d ∈ dictionary w E T := (mem_dictionary_iff hw hE).mpr
    ⟨0, k, isCut_zero, by omega, hk, fun q hq => hfirst q hq, hd⟩
  have ho := (occurrenceAt_eq_some hw hE).mpr ⟨hm, hd ▸ List.take_prefix _ _⟩
  have hpad : (List.range' (1 + T.length) w).filterMap (occurrenceAt w E T) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    have hle := (List.mem_range'_1.mp hi).1
    exact no_occurrence hw hE (Or.inr (by omega))
  rw [length_padded, List.range_eq_range', List.range'_succ]
  simp only [List.filterMap_cons, ho, phraseOccurrences_eq_scanned, hr, d]
  rw [← List.range'_append, List.filterMap_append, Nat.one_mul, hpad, List.append_nil]

private theorem findIdx?_eq_rank {α : Type*} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) :
    l.findIdx? p = (l.find? p).map l.idxOf := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a = true
    · simp [List.findIdx?_cons, ha]
    · simp only [List.findIdx?_cons, List.find?_cons, ha, ih]
      cases h : l.find? p with
      | none => rfl
      | some b =>
        have hb := List.find?_some h
        have hne : a ≠ b := fun he => ha (he ▸ hb)
        simp [List.idxOf_cons, hne]

/-- For any DNA text, positive width $w$, and decidable trigger set $E$ all of whose words have
length $w$, the scan yields exactly the substring-defined dictionary and the left-to-right list
of zero-based lexicographic phrase ranks. Source: Boucher et al., “Theory of prefix free parsing”,
definitions of $D$ and $P$; agreement of this particular scan with those definitions is proved here.
-/
theorem dictionaryAndParse_eq {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    dictionaryAndParse w E T = (dictionary w E T, parse w E T) := by
  have hps := occurrences_eq T hw hE
  have hD : (phraseOccurrences w E T).toFinset = dictionary w E T := by
    ext d
    rw [List.mem_toFinset, hps, List.mem_filterMap]
    constructor
    · rintro ⟨i, _, h⟩
      exact ((occurrenceAt_eq_some hw hE).mp h).1
    · intro h
      obtain ⟨i, k, _, hik, hk, _, hd⟩ := (mem_dictionary_iff hw hE).mp h
      have := hk.le hw hE
      exact ⟨i, List.mem_range.mpr (by rw [length_padded]; omega),
        (occurrenceAt_eq_some hw hE).mpr ⟨h, hd ▸ List.take_prefix _ _⟩⟩
  unfold dictionaryAndParse
  dsimp only
  rw [hD]
  congr 1
  rw [hps, List.map_filterMap]
  unfold parse
  apply congrArg (fun f => (List.range (padded w T).length).filterMap f)
  funext i
  exact (findIdx?_eq_rank (fun b : Word => decide (b <+: (padded w T).drop i))
    (dictionary w E T).sort).symm

/-- Fix a DNA sequence $T$, a positive width $w$, and a decidable set of DNA triggers all of
length $w$. Form $S$ from the suffixes longer than $w$ of phrases in the scanned dictionary $D$.
Then $S$ is prefix-free, strict order between its members survives arbitrary continuations, and
every suffix of $\# T \dashv^w$ longer than $w$ has exactly one prefix in $S$, given by the prefix
map. Strict order of those prefixes implies strict order of their text suffixes. A permutation of
$0, \dots, |T|$ sorts the padded suffixes (the last index denotes the whole marked text) exactly
when it is the suffix array of $T \dashv$. Finally, dictionary occurrences at $i < j$ with no
dictionary occurrence strictly between them overlap in exactly $w$ symbols. Source: Boucher et al.,
“Theory of prefix free parsing”, Lemmas 1–5 and the phrase overlap convention; transfer to the
scanned DNA dictionary with $\# < \dashv < A < C < G < T$ is derived here. -/
theorem scannedSuffixes {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    let D := (dictionaryAndParse w E T).1
    let S := (D.biUnion fun d => d.tails.toFinset).filter fun s => w < s.length
    (∀ s ∈ S, ∀ t ∈ S, s <+: t → s = t) ∧
    (∀ s ∈ S, ∀ t ∈ S, s < t → ∀ u v, s ++ u < t ++ v) ∧
    (∀ x, x <:+ padded w T → w < x.length →
      ∀ s, s ∈ S ∧ s <+: x ↔ s = prefixMap w E T x) ∧
    (∀ x y, x <:+ padded w T → y <:+ padded w T → w < x.length → w < y.length →
      prefixMap w E T x < prefixMap w E T y → x < y) ∧
    (∀ σ : List ℕ, σ.Perm (List.range (T.length + 1)) →
      ((σ.map (paddedSuffix w T)).Pairwise (· < ·) ↔ σ = suffixArray (T.map letter ++ [stop]))) ∧
    (∀ i j, ∀ d ∈ D, ∀ e ∈ D, d <+: (padded w T).drop i → e <+: (padded w T).drop j → i < j →
      (∀ q, i < q → q < j → ∀ b ∈ D, ¬ b <+: (padded w T).drop q) → j + w = i + d.length) := by
  rw [dictionaryAndParse_eq T hw hE]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _, _, hoverlap⟩ := prefixFreeParse_lemmas (T := T) hw hE
    (by decide) (by decide)
  exact ⟨h₁, h₂, h₃, h₄, h₅, hoverlap⟩

end Domains.Biology.ComputationalBiology.PrefixFreeParse
