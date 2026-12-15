/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.PrefixFreeParse

/-!
# One scan computing the prefix-free parse of a text

For a window length `w`, a set `E` of trigger strings over an alphabet `α` and a text `T` over
`α`, `scanOccurrences` reads `T` once, from its last letter to its first, keeping a buffer that
starts as `⊣^w`. After a letter is put in front of the buffer, the first `w` symbols of the buffer
are tested against `E′ = E ∪ {#, ⊣^w}`: if they are in `E′`, the whole buffer is emitted as a
phrase occurrence and only those `w` symbols are kept; otherwise the whole buffer is kept. At the
end `#` is put in front of the buffer, and the result is the first phrase occurrence. So the
window starting at each letter of `T` is tested once, and the phrase occurrences come out in text
order.
`scanDictionaryAndParse` turns the scanned occurrences into the set of phrases and the list of
their ranks in the sorted set.

For `0 < w` and every element of `E` of length `w`, `scanDictionaryAndParse_eq` shows that this
gives the dictionary `D` and the parse `P` of `Cslib.Bioinformatics.Indexing.PrefixFreeParse`,
for any linear order on the symbols. No running time or workspace bound is claimed.

C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, *Prefix-free parsing for
building big BWTs*, Algorithms for Molecular Biology 14 (2019), 13, Section "Theory of prefix
free parsing".
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.PrefixFreeParse

open Sym

variable {α : Type*} [DecidableEq α]

-- The state of the scan after reading `u` from its last letter to its first: the buffer and the
-- phrase occurrences emitted so far, in text order.
private def scanState (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)] (u : List α) :
    List (Sym α) × List (List (Sym α)) :=
  u.foldr (fun a (z : List (Sym α) × List (List (Sym α))) =>
    let d := letter a :: z.1
    if d.take w ∈ triggers w E then (d.take w, d :: z.2) else (d, z.2))
    (List.replicate w stop, [])

/-- **One scan producing the phrase occurrences of the prefix-free parse of a text.** Fix a
natural number $w$, a set $E$ of strings over an alphabet $\alpha$ and a text $T$ over $\alpha$,
and let $E' = E \cup \{\#, \dashv^w\}$, where $\#$ and $\dashv$ are two symbols that are not
letters. Read $T$ once, from its last letter to its first, keeping a buffer, initially
$\dashv^w$, and a list of strings, initially empty. For each letter $a$, put $a$ in front of the
buffer, giving a string $d$. If the first $w$ symbols of $d$ form a string in $E'$, put $d$ in
front of the list and make those $w$ symbols the buffer; otherwise make $d$ the buffer. After
the last step, put $\#$ in front of the buffer; the result is this string followed by the list.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing" (the dictionary and the parse are computed in one scan of the text);
this right-to-left scan is the construction given here. -/
def scanOccurrences (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)] (T : List α) :
    List (List (Sym α)) :=
  let z := T.foldr (fun a (z : List (Sym α) × List (List (Sym α))) =>
    let d := letter a :: z.1
    if d.take w ∈ triggers w E then (d.take w, d :: z.2) else (d, z.2))
    (List.replicate w stop, [])
  (start :: z.1) :: z.2

section Order

variable [LinearOrder (Sym α)]

/-- **Dictionary and parse from one scan of a text.** Fix a natural number $w$, a set $E$ of
strings over an alphabet $\alpha$, a text $T$ over $\alpha$, and a linear order on the letters
together with the symbols $\#$ and $\dashv$; strings are compared lexicographically. From the
list of strings produced by the one-scan construction `scanOccurrences` for $w$, $E$ and $T$,
form the set $D$ of its entries, and replace each entry of the list, in order and with
repetitions, by its rank in $D$, counted from $0$.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing" (the dictionary and the parse are computed in one scan of the text);
this construction from the scan is given here. -/
def scanDictionaryAndParse (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)] (T : List α) :
    Finset (List (Sym α)) × List ℕ :=
  let ps := scanOccurrences w E T
  (ps.toFinset, ps.map ps.toFinset.sort.idxOf)

end Order

section Proof

variable {w : ℕ} {E : Set (List α)} [DecidablePred (· ∈ E)] {T : List α}

private theorem scanState_cons (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)] (a : α)
    (u : List α) :
    scanState w E (a :: u) =
      let z := scanState w E u
      let d := letter a :: z.1
      if d.take w ∈ triggers w E then (d.take w, d :: z.2) else (d, z.2) := rfl

private theorem scanOccurrences_eq_scanState (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)]
    (T : List α) :
    scanOccurrences w E T = (start :: (scanState w E T).1) :: (scanState w E T).2 := rfl

-- The buffer runs from `i` through the end of the element of `E′` at the first cut at or after
-- `i`.
private def FirstCut (w : ℕ) (E : Set (List α)) (T : List α) (i : ℕ) (f : List (Sym α)) :
    Prop :=
  ∃ k, i ≤ k ∧ IsCut w E T k ∧ (∀ q, i ≤ q → q < k → ¬ IsCut w E T q) ∧
    f = ((padded w T).drop i).take (k + w - i)

variable [LinearOrder (Sym α)]

-- The least element of `D` occurring at position `i` of `#T⊣^w`, if any.
private def occurrenceAt (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)]
    (T : List α) (i : ℕ) : Option (List (Sym α)) :=
  (dictionary w E T).sort.find? fun d => d <+: (padded w T).drop i

private theorem occurrenceAt_eq_some (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {i : ℕ}
    {d : List (Sym α)} :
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

private theorem occurrenceAt_eq_none (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {i : ℕ}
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

private theorem scanState_spec (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) (u : List α)
    (i : ℕ) (hi : 0 < i) (hn : i + u.length = T.length + 1)
    (hu : (padded w T).drop i = u.map letter ++ List.replicate w stop) :
    FirstCut w E T i (scanState w E u).1 ∧
      (scanState w E u).2 = (List.range' i u.length).filterMap (occurrenceAt w E T) := by
  induction u generalizing i with
  | nil =>
    have he : i = T.length + 1 := by simpa using hn
    subst i
    refine ⟨⟨_, le_rfl, isCut_end, fun q h₁ h₂ => (by omega), ?_⟩, rfl⟩
    simp [scanState, hu]
  | cons a u ih =>
    have htail : (padded w T).drop (i + 1) = u.map letter ++ List.replicate w stop := by
      simpa [List.tail_drop] using congrArg List.tail hu
    obtain ⟨⟨k, hik, hk, hfirst, hf⟩, hrest⟩ :=
      ih (i + 1) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn) htail
    set d := letter a :: (scanState w E u).1 with hdword
    have hd : d = ((padded w T).drop i).take (k + w - i) := by
      rw [hu, show k + w - i = (k + w - (i + 1)) + 1 by omega]
      simp [d, hf, htail]
    have hpre : d <+: (padded w T).drop i := hd ▸ List.take_prefix _ _
    have hwin : d.take w = ((padded w T).drop i).take w := by
      rw [hd, List.take_take, Nat.min_eq_left (by omega)]
    have hcut : d.take w ∈ triggers w E ↔ IsCut w E T i := by
      rw [hwin]
      exact ⟨isCut_of_window, fun h => (h.window hw hE hi).1⟩
    rw [scanState_cons]
    simp only [← hdword]
    by_cases hc : IsCut w E T i
    · have hm : d ∈ dictionary w E T := (mem_dictionary_iff hw hE).mpr
        ⟨i, k, hc, by omega, hk, fun q hq => hfirst q (by omega), hd⟩
      have ho := (occurrenceAt_eq_some hw hE).mpr ⟨hm, hpre⟩
      simp only [hcut.mpr hc, ite_true, List.length_cons, List.range'_succ, List.filterMap_cons,
        ho, hrest, and_true]
      exact ⟨i, le_rfl, hc, fun q h₁ h₂ => (by omega), by simpa using hwin⟩
    · have hmiss := occurrenceAt_eq_none hw hE (Or.inl hc)
      have hneg := mt hcut.mp hc
      simp only [hneg, ite_false, List.length_cons, List.range'_succ, List.filterMap_cons,
        hmiss, hrest, and_true]
      refine ⟨k, by omega, hk, ?_, hd⟩
      intro q hq hqk
      rcases hq.eq_or_lt with rfl | hlt
      · exact hc
      · exact hfirst q (by omega) hqk

private theorem scanOccurrences_eq (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    scanOccurrences w E T =
      (List.range (padded w T).length).filterMap (occurrenceAt w E T) := by
  obtain ⟨⟨k, hk₁, hk, hfirst, hf⟩, hr⟩ :=
    scanState_spec (T := T) hw hE T 1 (by decide) (by omega) rfl
  let d := start :: (scanState w E T).1
  have hd : d = ((padded w T).drop 0).take (k + w - 0) := by
    simp only [List.drop_zero, Nat.sub_zero]
    rw [show k + w = (k + w - 1) + 1 by omega]
    change start :: (scanState w E T).1 = start :: _
    exact congrArg (start :: ·) hf
  have hm : d ∈ dictionary w E T := (mem_dictionary_iff hw hE).mpr
    ⟨0, k, isCut_zero, by omega, hk, fun q hq => hfirst q hq, hd⟩
  have ho := (occurrenceAt_eq_some hw hE).mpr ⟨hm, hd ▸ List.take_prefix _ _⟩
  have hpad : (List.range' (1 + T.length) w).filterMap (occurrenceAt w E T) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    have hle := (List.mem_range'_1.mp hi).1
    exact occurrenceAt_eq_none hw hE (Or.inr (by omega))
  rw [length_padded, List.range_eq_range', List.range'_succ]
  simp only [List.filterMap_cons, ho, scanOccurrences_eq_scanState, hr, d]
  rw [← List.range'_append, List.filterMap_append, Nat.one_mul, hpad, List.append_nil]

private theorem findIdx?_eq_rank {β : Type*} [BEq β] [LawfulBEq β] (p : β → Bool) (l : List β) :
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

/-- **The one scan computes the prefix-free parse of a text.** Let $w \ge 1$ be a natural
number, $E$ a set of strings of length $w$ over an alphabet $\alpha$, and $T$ a text over
$\alpha$, and fix a linear order on the letters together with the symbols $\#$ and $\dashv$.
Then the set of strings and the list of ranks computed from one scan of $T$
(`scanDictionaryAndParse`) are the dictionary $D$ and the parse $P$ of $T$ for $w$ and $E$.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing" (the dictionary and the parse are computed in one scan of the text);
the agreement of this scan with the definitions of $D$ and $P$ is proved here. -/
theorem scanDictionaryAndParse_eq (hw : 0 < w)
    (hE : ∀ e ∈ E, e.length = w) :
    scanDictionaryAndParse w E T = (dictionary w E T, parse w E T) := by
  have hps := scanOccurrences_eq (T := T) hw hE
  have hD : (scanOccurrences w E T).toFinset = dictionary w E T := by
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
  unfold scanDictionaryAndParse
  dsimp only
  rw [hD]
  congr 1
  rw [hps, List.map_filterMap]
  unfold parse
  apply congrArg (fun f => (List.range (padded w T).length).filterMap f)
  funext i
  exact (findIdx?_eq_rank (fun b : List (Sym α) => decide (b <+: (padded w T).drop i))
    (dictionary w E T).sort).symm

end Proof

end Cslib.Bioinformatics.Indexing.PrefixFreeParse
