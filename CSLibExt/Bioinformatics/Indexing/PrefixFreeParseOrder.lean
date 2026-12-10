/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SuffixArrayBWT
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Recursive prefix-free parse order

This materialized reference uses a linearly ordered alphabet and a fresh least sentinel: every
input letter is lifted with `WithBot.some`, including any separator. At each parsing level the
padded constructors supply an accepted terminal window of the requested width. `phrases` adds
the leading bottom window; `atSuffix` supplies the trailing one, and `trigger` accepts every
all-bottom window. The raw `scan` adds no padding and forces no hit: its parsing interpretation
requires a supplied terminal word of the requested width accepted by the supplied predicate.
Raw `cuts` likewise takes its terminal word as input and includes the endpoint unconditionally.

For positive widths and deterministic whole-window rules, start immediately after a designated
padded predecessor. The first field contains the letters through the first trigger, the second
all full phrase occurrences from that trigger onward. Mapping these occurrences to their dictionary
ranks gives the parse suffix *after* the owning phrase. Applying this comparison twice sorts the
original `|t|+1` row labels. Emitting letters at their padded predecessor indices retains the
single legitimate sentinel.

Oliva, Gagie and Boucher, *Recursive Prefix-Free Parsing for Building Big BWTs* (DCC 2023),
Lemmas 1–3, and Ferro et al., *Building a pangenome alignment index via recursive prefix-free
parsing* (2024), doi:10.1016/j.isci.2024.110933, give the ordering argument for overlapping
phrases and proper suffixes of length at least the window width. The DCC example permits
isolated `#` inside the input while excluding a run of `w` copies. Here no input letter is the
padding sentinel: an internal separator is an ordinary letter, so the trigger cuts need not
agree with a parse that treats that separator as padding. No such correspondence, workspace,
time, compression or streaming bound is claimed.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.PrefixFreeParseOrder

private def lastWindow {A : Type*} (w : ℕ) (s : List A) := s.drop (s.length - w)

private inductive Stops {A : Type*} (w : ℕ) (hit : List A → Bool) : List A → Prop
  | stop {s} (size : s.length = w) (yes : hit s = true) : Stops w hit s
  | more (a) {s} (tail : Stops w hit s) (no : hit ((a :: s).take w) = false) :
    Stops w hit (a :: s)

private theorem Stops.size {A : Type*} {w : ℕ} {hit : List A → Bool} {s : List A}
    (h : Stops w hit s) : w ≤ s.length := by
  induction h with
  | stop e _ => omega
  | more _ _ _ ih => simp; omega

private theorem Stops.prefix_eq {A : Type*} {w : ℕ} {hit : List A → Bool} {s t : List A}
    (hs : Stops w hit s) (ht : Stops w hit t) (hp : s <+: t) : s = t := by
  induction hs generalizing t with
  | stop sz yes =>
    cases ht with
    | stop sz' _ => exact hp.eq_of_length_le (by omega)
    | more b _ no =>
      have he := List.prefix_iff_eq_take.mp hp
      rw [sz] at he
      simp [← he, yes] at no
  | more a tail _ ih =>
    cases ht with
    | stop sz _ => exact hp.eq_of_length_le (by simp; have := tail.size; omega)
    | more b ht _ =>
      obtain ⟨rfl, ht'⟩ := List.cons_prefix_cons.mp hp
      rw [ih ht ht']

/-- Scan the letters of the final list argument with the supplied `endWord` and predicate `hit`.
This raw function adds no padding and forces no trigger. If `endWord` has length `w` and is
accepted by `hit`, the first field extends through the first accepted width-`w` window, and the
second lists full phrase occurrences starting at that window. For an arbitrary terminal word
only the recursion is specified; in particular, `scan` returns `(endWord, [])` at the endpoint. -/
def scan {A : Type*} (w : ℕ) (hit : List A → Bool) (endWord : List A) :
    List A → List A × List (List A)
  | [] => (endWord, [])
  | a :: s =>
    let (front, rest) := scan w hit endWord s
    let word := a :: front
    if hit (word.take w) then (word.take w, word :: rest) else (word, rest)

private def spell {A : Type*} (w : ℕ) (ps : List (List A)) := ps.flatMap (List.drop w)

private theorem scan_spell {A : Type*} (w : ℕ) (hit : List A → Bool) (e s : List A) :
    (scan w hit e s).1 ++ spell w (scan w hit e s).2 = s ++ e := by
  induction s with
  | nil => simp [scan, spell]
  | cons a s ih =>
    generalize hz : scan w hit e s = z at *
    obtain ⟨f, p⟩ := z
    simp only [scan, hz, List.cons_append]
    split
    · simpa [spell, ← List.append_assoc] using congrArg (a :: ·) ih
    · exact congrArg (a :: ·) ih

private inductive Chain {A : Type*} (w : ℕ) (hit : List A → Bool) :
    List A → List (List A) → Prop
  | nil (window) : Chain w hit window []
  | cons (a) {f ps} (hs : Stops w hit f) (rest : Chain w hit (lastWindow w f) ps) :
    Chain w hit ((a :: f).take w) ((a :: f) :: ps)

private theorem last_cons {A : Type*} {w : ℕ} {f : List A} (a : A) (h : w ≤ f.length) :
    lastWindow w (a :: f) = lastWindow w f := by
  simp only [lastWindow, List.length_cons]
  rw [show f.length + 1 - w = (f.length - w) + 1 by omega, List.drop_succ_cons]

private theorem scan_valid {A : Type*} (w : ℕ) (hit : List A → Bool) (e s : List A)
    (he : e.length = w) (hy : hit e = true) :
    Stops w hit (scan w hit e s).1 ∧
      Chain w hit (lastWindow w (scan w hit e s).1) (scan w hit e s).2 := by
  induction s with
  | nil => exact ⟨.stop he hy, .nil _⟩
  | cons a s ih =>
    generalize hz : scan w hit e s = z at *
    obtain ⟨f, ps⟩ := z
    obtain ⟨hf, hc⟩ := ih
    change Stops w hit f at hf
    have hn := hf.size
    simp only [scan, hz]
    split <;> rename_i h
    · have sz : ((a :: f).take w).length = w := by simp; omega
      refine ⟨.stop sz h, ?_⟩
      simpa only [lastWindow, sz, Nat.sub_self, List.drop_zero] using (Chain.cons a hf hc)
    · exact ⟨.more a hf (by simpa using h), by simpa only [last_cons a hn] using hc⟩

private theorem Chain.nonempty_spell {A : Type*} {w : ℕ} {hit : List A → Bool}
    {u p : List A} {ps : List (List A)} (hc : Chain w hit u (p :: ps)) :
    spell w (p :: ps) ≠ [] := by
  cases hc with
  | cons a hf _ =>
    have h := hf.size
    intro he
    have := congrArg List.length he
    simp [spell] at this
    omega

/-- If `f` and `g` both satisfy `Stops w hit`, then `a :: f <+: b :: g` forces equality. -/
private theorem Stops.cons_prefix_eq {A : Type*} {w : ℕ} {hit : List A → Bool} {a b : A}
    {f g : List A} (hf : Stops w hit f) (hg : Stops w hit g) (h : a :: f <+: b :: g) :
    a :: f = b :: g := by
  obtain ⟨rfl, sub⟩ := List.cons_prefix_cons.mp h
  rw [hf.prefix_eq hg sub]

private theorem Chain.spell_lt {A : Type*} [LinearOrder A] {w : ℕ} {hit : List A → Bool}
    {u : List A} {ps qs : List (List A)} (hp : Chain w hit u ps) (hq : Chain w hit u qs) :
    spell w ps < spell w qs ↔ ps < qs := by
  induction hp generalizing qs with
  | nil =>
    cases qs with
    | nil => simp
    | cons q qs => simpa [spell, List.nil_lt_iff] using hq.nonempty_spell
  | @cons a f ps hf hc ih =>
    generalize hw : (a :: f).take w = win at hq
    cases hq with
    | nil => simp [spell]
    | @cons b g qs hg hd =>
      have order := List.append_lt_append_iff_lt_of_prefix
        (l₁ := a :: f) (l₂ := b :: g) (l₃ := spell w ps) (l₄ := spell w qs)
        (hf.cons_prefix_eq hg) (hg.cons_prefix_eq hf)
      have join (q : List A) (qs : List (List A)) :
          q.take w ++ spell w (q :: qs) = q ++ spell w qs := by
        simp [spell, ← List.append_assoc]
      rw [← join (a :: f) ps, ← join (b :: g) qs, ← hw, List.append_left_lt_iff] at order
      rw [order, List.cons_lt_cons_iff (a := a :: f) (b := b :: g)]
      refine or_congr_right (and_congr_right fun he => ?_)
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simpa using ih hd

private theorem scan_front {A : Type*} (w : ℕ) (hit : List A → Bool) (e s : List A)
    (he : e.length = w) (hy : hit e = true) :
    (scan w hit e s).1.take w = (s ++ e).take w := by
  rw [← scan_spell w hit e s, List.take_append_of_le_length (scan_valid w hit e s he hy).1.size]

private theorem scan_initial {A : Type*} (w : ℕ) (hit : List A → Bool) (e s : List A)
    (he : e.length = w) (hy : hit e = true) (h : hit ((s ++ e).take w) = true) :
    (scan w hit e s).1 = (s ++ e).take w := by
  rw [← scan_front w hit e s he hy] at h ⊢
  generalize hz : (scan w hit e s).1 = f at *
  have hs := (scan_valid w hit e s he hy).1
  rw [hz] at hs
  cases hs with
  | stop sz _ => simp [← sz]
  | more _ _ no => simp [no] at h

private theorem scan_owner {A : Type*} (w : ℕ) (hit : List A → Bool) (e l s : List A) :
    let z := scan w hit e s
    let t := scan w hit e (l ++ s)
    (t.1 = l ++ z.1 ∧ t.2 = z.2) ∨
      ∃ before pre, pre ≠ [] ∧ t.2 = before ++ (pre ++ z.1) :: z.2 := by
  induction l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons a l ih =>
    dsimp only at *
    simp only [List.cons_append, scan]
    generalize hz : scan w hit e (l ++ s) = z at *
    obtain ⟨f, ps⟩ := z
    dsimp only at ih ⊢
    rcases ih with ⟨hf, hp⟩ | ⟨before, pre, hn, ht⟩
    · split
      · exact Or.inr ⟨[], a :: l, List.cons_ne_nil _ _, by simp [← hf, hp]⟩
      · exact Or.inl ⟨by simp [← hf], hp⟩
    · split
      · exact Or.inr ⟨(a :: f) :: before, pre, hn, by simp [ht]⟩
      · exact Or.inr ⟨before, pre, hn, ht⟩

/-- A width-`w` block of fresh bottom symbols, disjoint from any input alphabet. -/
def pad {A : Type*} (w : ℕ) : List (WithBot A) := List.replicate w ⊥

/-- Accept the entire bottom window or any word accepted by `rule`. The parser calls this
predicate on width-`w` windows; on arbitrary lists it is still a total Boolean function. -/
def trigger {A : Type*} [DecidableEq A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (s : List (WithBot A)) := decide (s = pad w) || rule s

/-- Scan `s` followed by the supplied width's all-bottom terminal window, which `trigger` accepts.
The first field is the letters through the first accepted window. The second lists full phrase
occurrences starting at that window, not dictionary ranks. For a real row of the padded text,
start immediately after its designated predecessor: mapping those occurrences to their ranks
then gives the rank-parse suffix *after* the owning phrase. Starting at the predecessor instead
can retain that phrase. -/
def atSuffix {A : Type*} [DecidableEq A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (s : List (WithBot A)) := scan w (trigger w rule) (pad w) s

/-- Full phrase occurrences in text order, with repetitions. Every input letter of `t`, including
any separator, is lifted away from the fresh bottom used to pad both ends. For `w > 1`, each
phrase runs from an accepted length-`w` window start through the end of the next one, even if
those windows overlap. Every occurrence of the all-bottom window is accepted. -/
def phrases {A : Type*} [DecidableEq A] (w : ℕ) (rule : List (WithBot A) → Bool) (t : List A) :=
  (atSuffix w rule (pad w ++ t.map WithBot.some)).2

private theorem initial_window {A : Type*} [DecidableEq A] (w : ℕ)
    (rule : List (WithBot A) → Bool) (t : List A) :
    (atSuffix w rule (pad w ++ t.map WithBot.some)).1 = pad w := by
  have hw : ((pad w ++ t.map WithBot.some) ++ pad w).take w = pad w := by
    simp [List.append_assoc, pad]
  exact (scan_initial w _ _ _ (by simp [pad]) (by simp [trigger])
    (by rw [hw]; simp [trigger])).trans hw

private theorem Chain.word {A : Type*} {w : ℕ} {hit : List A → Bool} {u : List A}
    {ps : List (List A)} (h : Chain w hit u ps) {p} (hp : p ∈ ps) :
    ∃ a f, p = a :: f ∧ Stops w hit f := by
  induction h with
  | nil => simp at hp
  | cons a hs _ ih =>
    rcases List.mem_cons.mp hp with rfl | hn
    · exact ⟨a, _, rfl, hs⟩
    · exact ih hn

private theorem Stops.drop {A : Type*} {w : ℕ} {hit : List A → Bool} {s : List A}
    (hs : Stops w hit s) (i : ℕ) (hi : i + w ≤ s.length) : Stops w hit (s.drop i) := by
  induction hs generalizing i with
  | stop sz yes =>
    have : i = 0 := by omega
    simpa [this] using Stops.stop sz yes
  | more a tail no ih =>
    cases i with
    | zero => exact .more a tail no
    | succ i => exact ih i (by simp only [List.length_cons] at hi; omega)

/-- Lexicographically sorted distinct full phrases of the doubly padded text. A cut is made at
**each occurrence of a length-`w` window** accepted by `rule` or equal to the all-bottom window.
Accepting a list of another length creates no cut, even if that list occurs in the text. -/
def dictionary {A : Type*} [LinearOrder A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) := (phrases w rule t).toFinset.sort

/-- For a text over a linearly ordered alphabet, encode every observed phrase by its zero-based
rank in the sorted dictionary for the same width and trigger. Occurrences are not deduplicated. -/
def parse {A : Type*} [LinearOrder A] (w : ℕ) (rule : List (WithBot A) → Bool) (t : List A) :=
  (phrases w rule t).map (dictionary w rule t).idxOf

/-- Looking up every rank in the parse of any ordered text recovers all its phrase occurrences
in text order, with multiplicities; the default value is never used. -/
theorem decode_parse {A : Type*} [LinearOrder A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) : (parse w rule t).map (fun i => (dictionary w rule t).getD i []) =
      phrases w rule t := by
  rw [parse, List.map_map, List.map_congr_left (g := id) (fun p hp => ?_), List.map_id]
  have hm : p ∈ dictionary w rule t := by simpa [dictionary] using hp
  have hi := List.idxOf_lt_length_iff.mpr hm
  exact (List.getD_eq_getElem _ _ hi).trans (List.getElem_idxOf hi)

/-- Starting with the mandatory left window and appending each decoded phrase after its first
`w` letters recovers the doubly padded text for every linearly ordered alphabet, text, width and
whole-window rule. -/
theorem reconstruct {A : Type*} [LinearOrder A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) : pad w ++ List.flatMap (List.drop w)
      ((parse w rule t).map (fun i => (dictionary w rule t).getD i [])) =
      (pad w ++ t.map WithBot.some) ++ pad w := by
  rw [decode_parse]
  conv_lhs => lhs; rw [← initial_window w rule t]
  exact scan_spell w _ _ _

/-- The phrases of the padded text form a `Chain` for `trigger w rule` from the window `pad w`. -/
private theorem phrases_chain {A : Type*} [DecidableEq A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) : Chain w (trigger w rule) (pad w) (phrases w rule t) := by
  have hc := (scan_valid w (trigger w rule) (pad w) (pad w ++ t.map WithBot.some)
    (by simp [pad]) (by simp [trigger])).2
  have hp : lastWindow w (pad (A := A) w) = pad w := by simp [lastWindow, pad]
  rwa [← atSuffix, initial_window, hp] at hc

private theorem member_stop {A : Type*} [LinearOrder A] {w : ℕ} {rule : List (WithBot A) → Bool}
    {t : List A} {p} (hp : p ∈ dictionary w rule t) {s} (hs : s <:+ p)
    (hlt : s.length < p.length) (hw : w ≤ s.length) : Stops w (trigger w rule) s := by
  obtain ⟨a, f, rfl, hf⟩ := (phrases_chain w rule t).word (by simpa [dictionary] using hp)
  rw [List.suffix_iff_eq_drop.mp hs]
  simp only [List.length_cons] at hlt ⊢
  rw [show f.length + 1 - s.length = (f.length - s.length) + 1 by omega, List.drop_succ_cons]
  exact hf.drop _ (by omega)

/-- Distinct proper suffixes of dictionary phrases cannot prefix one another if both have
length at least the window width. Both phrases are actual entries of the same sorted dictionary
for a word-dependent trigger on a doubly padded text; equality at width `w` is included. -/
theorem properSuffix_prefix_free {A : Type*} [LinearOrder A] {w : ℕ}
    {rule : List (WithBot A) → Bool} {t : List A} {p q s u : List (WithBot A)}
    (hp : p ∈ dictionary w rule t) (hq : q ∈ dictionary w rule t) (hs : s <:+ p) (hu : u <:+ q)
    (hsp : s.length < p.length) (huq : u.length < q.length) (hws : w ≤ s.length)
    (hwu : w ≤ u.length) (hpre : s <+: u) : s = u :=
  (member_stop hp hs hsp hws).prefix_eq (member_stop hq hu huq hwu) hpre

/-- For a width `w` and a text position `j`, scan the actual context starting at `w+j` in the
doubly padded text. For `j ≤ |t|` and `w > 1`, this is the proper phrase suffix after the
predecessor at `w-1+j`, together with all full phrases beginning at its final trigger. Positions
past the text are totalized to the terminal context, not counted as rows. -/
def context {A : Type*} [DecidableEq A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) (j : ℕ) := atSuffix w rule ((t.drop j).map WithBot.some)

/-- For positive width and a deterministic word rule, the scan from a row context in the
padded text splits the phrase occurrences into earlier phrases, an owning phrase ending with
the proper context suffix, and exactly the subsequent phrases returned by the scan. Indices
past the text denote its terminal context. Repeated phrases remain separate occurrences. -/
theorem occurrence_split {A : Type*} [DecidableEq A] {w : ℕ} (hw : 0 < w)
    (rule : List (WithBot A) → Bool) (t : List A) (j : ℕ) :
    ∃ before pre, pre ≠ [] ∧ phrases w rule t =
      before ++ (pre ++ (context w rule t j).1) :: (context w rule t j).2 := by
  let l := pad w ++ (t.take j).map WithBot.some
  let s := (t.drop j).map WithBot.some
  have he : l ++ s = pad w ++ t.map WithBot.some := by
    simp [l, s, List.append_assoc]
  have ho := scan_owner w (trigger w rule) (pad w) l s
  rw [he] at ho
  rcases ho with ⟨bad, _⟩ | good
  · change (atSuffix w rule (pad w ++ t.map WithBot.some)).1 = l ++ (atSuffix w rule s).1 at bad
    rw [initial_window] at bad
    have sz := congrArg List.length bad
    have hf := (scan_valid w (trigger w rule) (pad w) s (by simp [pad]) (by simp [trigger])).1.size
    change w ≤ (atSuffix w rule s).1.length at hf
    simp only [l, pad, List.length_append, List.length_replicate, List.length_map] at sz
    omega
  · exact good

/-- Suffix start in the parse *after* the owning phrase, computed by counting the actual
remaining phrase occurrences. For valid text rows and positive width it is at least one;
at the terminal trigger it is the length of the parse, representing the empty continuation. -/
def nextStart {A : Type*} [DecidableEq A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) (j : ℕ) := (phrases w rule t).length - (context w rule t j).2.length

/-- For positive width and any row of an ordered text, dropping the parse up to the next
phrase gives exactly the dictionary ranks of the actual continuation. Out-of-range row
indices are totalized to the same context as the terminal row. -/
theorem parse_drop_next {A : Type*} [LinearOrder A] {w : ℕ} (hw : 0 < w)
    (rule : List (WithBot A) → Bool) (t : List A) (j : ℕ) :
    (parse w rule t).drop (nextStart w rule t j) =
      (context w rule t j).2.map (dictionary w rule t).idxOf := by
  obtain ⟨before, pre, _, he⟩ := occurrence_split hw rule t j
  rw [parse, ← List.map_drop, nextStart, he]
  simp only [List.length_append, List.length_cons]
  rw [show before.length + ((context w rule t j).2.length + 1) - (context w rule t j).2.length =
    before.length + 1 by omega, List.drop_append]
  simp

private theorem ranked_lt {A : Type*} [LinearOrder A] [BEq A] [LawfulBEq A] {d x y : List A}
    (hd : d.SortedLT)
    (hx : x ⊆ d) (hy : y ⊆ d) : x.map d.idxOf < y.map d.idxOf ↔ x < y := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a x ih =>
    cases y with
    | nil => simp
    | cons b y =>
      have ha := List.idxOf_lt_length_iff.mpr (hx List.mem_cons_self)
      have hb := List.idxOf_lt_length_iff.mpr (hy List.mem_cons_self)
      have ho := hd.getElem_lt_getElem_iff (hi := ha) (hj := hb)
      rw [List.getElem_idxOf ha, List.getElem_idxOf hb] at ho
      have eqv : d.idxOf a = d.idxOf b ↔ a = b := by
        constructor
        · intro hab
          calc a = d[d.idxOf a] := (List.getElem_idxOf ha).symm
               _ = d[d.idxOf b] := by simp [hab]
               _ = b := List.getElem_idxOf hb
        · rintro rfl; rfl
      simp only [List.map_cons, List.cons_lt_cons_iff, ← ho, eqv]
      rw [ih (y := y) (fun _ hm => hx (List.mem_cons_of_mem _ hm))
        (fun _ hm => hy (List.mem_cons_of_mem _ hm))]

private theorem padded_lt {A : Type*} [LinearOrder A] (w : ℕ) (hw : 0 < w) (s t : List A) :
    s.map WithBot.some ++ pad w < t.map WithBot.some ++ pad w ↔ s < t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp
    | cons b t =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
      simp [pad, List.replicate_succ, List.cons_lt_cons_iff]
  | cons a s ih =>
    cases t with
    | nil =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
      simp [pad, List.replicate_succ, List.cons_lt_cons_iff]
    | cons b t => simp [List.cons_lt_cons_iff, ih]

private theorem valid_context {A : Type*} [LinearOrder A] (w : ℕ) (rule : List (WithBot A) → Bool)
    (t : List A) (j : ℕ) :
    Stops w (trigger w rule) (context w rule t j).1 ∧
      Chain w (trigger w rule) (lastWindow w (context w rule t j).1) (context w rule t j).2 :=
  scan_valid _ _ _ _ (by simp [pad]) (by simp [trigger])

private theorem context_mem {A : Type*} [LinearOrder A] {w : ℕ} (hw : 0 < w)
    (rule : List (WithBot A) → Bool) (t : List A) (j : ℕ) :
    (context w rule t j).2 ⊆ dictionary w rule t := by
  obtain ⟨b, p, _, h⟩ := occurrence_split hw rule t j
  intro a ha
  simp [dictionary, h, ha]

/-- For a positive width, a deterministic word trigger (with the bottom window forced) and a
linearly ordered text, two suffix starts compare first by their actual proper phrase suffixes
and, only on equality, by the suffixes of the rank parse starting *after* the owning phrases.
This includes the empty text suffix; indices past the text denote that same empty suffix. -/
theorem suffix_lt_iff {A : Type*} [LinearOrder A] {w : ℕ} (hw : 0 < w)
    (r : List (WithBot A) → Bool) (t : List A) (i j : ℕ) : t.drop i < t.drop j ↔
    (context w r t i).1 < (context w r t j).1 ∨
      (context w r t i).1 = (context w r t j).1 ∧
      (parse w r t).drop (nextStart w r t i) < (parse w r t).drop (nextStart w r t j) := by
  let x := context w r t i
  let y := context w r t j
  obtain ⟨hx, hc⟩ := valid_context w r t i
  obtain ⟨hy, hd⟩ := valid_context w r t j
  have sx : x.1 ++ spell w x.2 = (t.drop i).map WithBot.some ++ pad w := scan_spell _ _ _ _
  have sy : y.1 ++ spell w y.2 = (t.drop j).map WithBot.some ++ pad w := scan_spell _ _ _ _
  rw [← padded_lt w hw, ← sx, ← sy, List.append_lt_append_iff_lt_of_prefix
    (hx.prefix_eq hy) (hy.prefix_eq hx), parse_drop_next hw, parse_drop_next hw]
  apply or_congr_right
  by_cases h : x.1 = y.1
  · change Chain w _ (lastWindow w x.1) x.2 at hc
    rw [h] at hc
    have ord := hc.spell_lt hd
    have rank := ranked_lt ((phrases w r t).toFinset.sortedLT_sort)
      (context_mem hw r t i) (context_mem hw r t j)
    exact and_congr_right fun _ => ord.trans rank.symm
  · exact iff_of_false (fun hz => h hz.1) (fun hz => h hz.1)

/-- The three materialized components for row `j` of `t`: its proper suffix, the proper suffix
at its next parse position in a second parse, and the remaining meta-parse ranks. Both word
rules force their own fresh bottom window. For positive widths and `j ≤ |t|` these are actual
occurrence keys; indices beyond the text repeat the terminal context. -/
def key {A : Type*} [LinearOrder A] (w v : ℕ) (r : List (WithBot A) → Bool)
    (s : List (WithBot ℕ) → Bool) (t : List A) (j : ℕ) :=
  let p := parse w r t
  let h := nextStart w r t j
  ((context w r t j).1, (context v s p h).1, (parse v s p).drop (nextStart v s p h))

/-- Strict lexicographic comparison of two materialized triples: inspect the meta-suffix only
on a first-level tie, and the remaining meta-parse only on a tie at both earlier levels. -/
abbrev KeyLT {A : Type*} [LinearOrder A]
    (x y : List (WithBot A) × List (WithBot ℕ) × List ℕ) :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)

/-- On a linearly ordered text, for two positive widths and deterministic word-trigger rules
with mandatory bottom windows, the actual two-level keys compare exactly as the two original
suffixes. Each equal proper suffix is resolved at the next parse position, preserving ties
between repeated occurrences until the first differing component. -/
theorem key_lt_iff {A : Type*} [LinearOrder A] {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (r : List (WithBot A) → Bool) (s : List (WithBot ℕ) → Bool) (t : List A) (i j : ℕ) :
    KeyLT (key w v r s t i) (key w v r s t j) ↔ t.drop i < t.drop j := by
  rw [suffix_lt_iff hw r, suffix_lt_iff hv s]
  rfl

/-- Sort exactly the `|t|+1` real row labels by their two-level occurrence keys for the supplied
widths and trigger rules. Label `j` corresponds to predecessor `w-1+j` in the padded text for
positive width, so the legitimate bottom character is retained and padding-only rows are not. -/
def rows {A : Type*} [LinearOrder A] (w v : ℕ) (r : List (WithBot A) → Bool)
    (s : List (WithBot ℕ) → Bool) (t : List A) :=
  let k := key w v r s t
  (List.range (t.length + 1)).mergeSort (fun i j => !decide (KeyLT (k j) (k i)))

private theorem term_drop {A : Type*} (t : List A) {j : ℕ} (h : j ≤ t.length) :
    (BWT.withSentinel t).drop j = (t.drop j).map WithBot.some ++ [⊥] := by
  unfold BWT.withSentinel
  rw [List.drop_append_of_le_length (by simpa using h), List.map_drop]

private theorem sort_agree {A : Type*} {l : List A} {r s : A → A → Bool}
    (h : ∀ a ∈ l, ∀ b ∈ l, r a b = s a b) : l.mergeSort r = l.mergeSort s := by
  simpa only [List.map_id] using (List.map_mergeSort (f := id) (r := r) (s := s) h)

/-- For positive widths at both levels and any whole-window rules, sorting two-level occurrence
keys gives the canonical suffix array of the *singly* terminated input, as an equality of row
labels, not just of preceding letters. Holds also for empty input and repeated phrases. -/
theorem rows_eq_suffixArray {A : Type*} [LinearOrder A] {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (r : List (WithBot A) → Bool) (s : List (WithBot ℕ) → Bool) (t : List A) :
    rows w v r s t = Cslib.Algorithms.Lean.SuffixArray.suffixArray (BWT.withSentinel t) := by
  have len : (BWT.withSentinel t).length = t.length + 1 := by simp [BWT.withSentinel]
  unfold rows Cslib.Algorithms.Lean.SuffixArray.suffixArray
  rw [len]
  apply sort_agree
  intro a ha b hb
  rw [List.mem_range] at ha hb
  have h := padded_lt (A := A) 1 (by decide) (t.drop b) (t.drop a)
  simp only [pad, List.replicate_one] at h
  simp only [key_lt_iff hw hv, Cslib.Algorithms.Lean.SuffixArray.suffix,
    term_drop t (show a ≤ t.length by omega), term_drop t (show b ≤ t.length by omega)]
  simp only [← not_lt, h, decide_not]

/-- On an ordered alphabet, emit symbols at the padded predecessor indices of the real rows
sorted by the supplied two-level keys. At positive width, label `j = 0` emits the last leading
bottom; each label `0 < j ≤ |t|` emits letter `j-1`, including the last letter for `j = |t|`. -/
def transform {A : Type*} [LinearOrder A] (w v : ℕ) (r : List (WithBot A) → Bool)
    (s : List (WithBot ℕ) → Bool) (t : List A) :=
  (rows w v r s t).map fun j => (pad w ++ t.map WithBot.some).getD (w - 1 + j) ⊥

private theorem pred_eq {A : Type*} {w : ℕ} (hw : 0 < w) (t : List A) {j : ℕ}
    (hj : j ≤ t.length) : (pad w ++ t.map WithBot.some).getD (w - 1 + j) ⊥ =
      (BWT.withSentinel t).getD ((j + t.length) % (t.length + 1)) ⊥ := by
  simp only [List.getD_eq_getElem?_getD, BWT.withSentinel]
  cases j with
  | zero =>
    have h : w - 1 < w := by omega
    simp [pad, h, Nat.mod_eq_of_lt (Nat.lt_succ_self _), List.getElem?_append]
  | succ k =>
    have hk : k < t.length := by omega
    have hm : (k + 1 + t.length) % (t.length + 1) = k := by
      rw [show k + 1 + t.length = k + (t.length + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm, List.getElem?_append_right (by simp [pad]; omega),
      List.getElem?_append_left (by simpa using hk)]
    congr 2
    simp [pad]; omega

/-- For any linearly ordered input alphabet, positive widths, and two deterministic whole-window
rules, sorting by recursive parse keys and emitting the real rows' padded predecessors gives
the canonical single-sentinel BWT. Each parsing level forces its all-bottom window to trigger;
its bottom is fresh, distinct from every input letter, including an internal separator or a
rank zero. Both parses and their contexts are materialized. This is an output theorem, not a
bounded-workspace construction or a correspondence for treating internal separators as padding. -/
theorem transform_eq_bwt {A : Type*} [LinearOrder A] {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (r : List (WithBot A) → Bool) (s : List (WithBot ℕ) → Bool) (t : List A) :
    transform w v r s t = BWT.bwt t := by
  rw [transform, rows_eq_suffixArray hw hv, SuffixArrayBWT.bwt_eq_map_suffixArray]
  apply List.map_congr_left
  intro i hi
  rw [Cslib.Algorithms.Lean.SuffixArray.mem_suffixArray_iff] at hi
  exact pred_eq hw t (by simpa [BWT.withSentinel, Nat.lt_succ_iff] using hi)

/-- All trigger starts in `s ++ e`, relative to `s`, when `e` is a width-`w` accepted terminal
window. At each letter test the next whole window, without skipping overlapping matches. On
raw inputs the endpoint is included unconditionally, even when `e` is not an accepted window. -/
def cuts {A : Type*} (w : ℕ) (hit : List A → Bool) (e : List A) : List A → List ℕ
  | [] => [0]
  | a :: s =>
    let later := (cuts w hit e s).map (· + 1)
    if hit (((a :: s) ++ e).take w) then 0 :: later else later

/-- Starting at `d`, accumulate each supplied phrase's length minus the overlap `w`, including
the terminal cut. For arbitrary word lists subtraction saturates; actual parse phrases are
strictly longer than `w` and this gives increasing starts. -/
def starts {A : Type*} (w d : ℕ) : List (List A) → List ℕ
  | [] => [d]
  | p :: ps => d :: starts w (d + (p.length - w)) ps

private theorem starts_succ {A : Type*} (w d : ℕ) (ps : List (List A)) :
    starts w (d + 1) ps = (starts w d ps).map (· + 1) := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    simp only [starts, List.map_cons, List.cons.injEq, true_and]
    rw [show d + 1 + (p.length - w) = d + (p.length - w) + 1 by omega, ih]

private theorem scan_cuts {A : Type*} (w : ℕ) (hit : List A → Bool) (e s : List A)
    (he : e.length = w) (hy : hit e = true) :
    starts w ((scan w hit e s).1.length - w) (scan w hit e s).2 = cuts w hit e s := by
  induction s with
  | nil => simp [starts, scan, cuts, he]
  | cons a s ih =>
    have hs := scan_spell w hit e s
    have hn := (scan_valid w hit e s he hy).1.size
    generalize hz : scan w hit e s = z at *
    obtain ⟨f, ps⟩ := z
    change w ≤ f.length at hn
    change f ++ spell w ps = s ++ e at hs
    have ha : (((a :: s) ++ e).take w) = (a :: f).take w := by
      rw [List.cons_append, ← hs, ← List.cons_append, List.take_append_of_le_length]
      simp; omega
    simp only [scan, cuts, hz, ha]
    split <;> simp only [starts, List.length_take, List.length_cons,
      Nat.min_eq_left (show w ≤ f.length + 1 by omega), Nat.sub_self, Nat.zero_add]
    all_goals rw [show f.length + 1 - w = f.length - w + 1 by omega, starts_succ, ih]

/-- For every text and window width, accumulating the lengths of its actual phrase occurrences
minus `w` yields exactly all accepted window starts in `⊥^w T ⊥^w`, in order, including both
endpoints. The word rule always includes the all-bottom window. Consecutive starts, even ones
less than `w` apart, therefore delimit the phrases with a `w`-letter overlap. -/
theorem starts_eq_cuts {A : Type*} [DecidableEq A] (w : ℕ) (r : List (WithBot A) → Bool)
    (t : List A) : starts w 0 (phrases w r t) =
      cuts w (trigger w r) (pad w) (pad w ++ t.map WithBot.some) := by
  have hz : (atSuffix w r (pad w ++ t.map WithBot.some)).1.length - w = 0 := by
    rw [initial_window]; simp [pad]
  conv_lhs => arg 2; rw [← hz]
  exact scan_cuts w (trigger w r) _ _ (by simp [pad]) (by simp [trigger])

/-- A prefix relation between full phrases belonging to the same dictionary for a deterministic
word trigger on a doubly padded text implies that those phrases are equal. -/
theorem dictionary_prefix_free {A : Type*} [LinearOrder A] {w : ℕ} {r : List (WithBot A) → Bool}
    {t : List A} {p q : List (WithBot A)} (hp : p ∈ dictionary w r t) (hq : q ∈ dictionary w r t)
    (h : p <+: q) : p = q := by
  obtain ⟨a, f, rfl, hf⟩ := (phrases_chain w r t).word (by simpa [dictionary] using hp)
  obtain ⟨b, g, rfl, hg⟩ := (phrases_chain w r t).word (by simpa [dictionary] using hq)
  exact hf.cons_prefix_eq hg h

/-- For `0 < w` and a real row `j ≤ |t|`, split the actual phrase sequence at the owner of
padded predecessor `w+j-1`. The context begins precisely `pre.length` letters into that phrase,
its length is at least `w`, and the parse suffix after the owner starts at `before.length+1`.
`before` counts phrase occurrences, not dictionary entries, even when phrases repeat. -/
theorem occurrence_position {A : Type*} [LinearOrder A] {w : ℕ} (hw : 0 < w)
    (r : List (WithBot A) → Bool) (t : List A) {j : ℕ} (hj : j ≤ t.length) :
    ∃ before pre, pre ≠ [] ∧ phrases w r t =
      before ++ (pre ++ (context w r t j).1) :: (context w r t j).2 ∧
      w + j = (before.flatMap (List.drop w)).length + pre.length ∧
      w ≤ (context w r t j).1.length ∧ nextStart w r t j = before.length + 1 := by
  obtain ⟨b, p, hp, he⟩ := occurrence_split hw r t j
  have h₁ := congrArg List.length (reconstruct w r t)
  rw [decode_parse, he] at h₁
  have h₂ := congrArg List.length (scan_spell w (trigger w r) (pad w) ((t.drop j).map WithBot.some))
  change ((context w r t j).1 ++ spell w (context w r t j).2).length = _ at h₂
  have hs := (valid_context w r t j).1.size
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_drop,
    pad, List.length_replicate, List.length_map] at h₁
  simp only [spell, List.length_append, List.length_drop, List.length_map, pad,
    List.length_replicate] at h₂
  refine ⟨b, p, hp, he, ?_, hs, ?_⟩
  · omega
  · simp only [nextStart, he, List.length_append, List.length_cons]; omega

private theorem Chain.slice {A : Type*} {w : ℕ} {hit : List A → Bool} (before : List (List A))
    (p : List A) (after : List (List A)) {u : List A} (hc : Chain w hit u (before ++ p :: after)) :
    ((u ++ spell w (before ++ p :: after)).drop (spell w before).length).take p.length = p := by
  induction before generalizing u with
  | nil =>
    cases hc with
    | cons a hf _ => simp [spell, ← List.append_assoc]
  | cons q b ih =>
    cases hc with
    | @cons a f _ hf hc =>
      have hn := hf.size
      have join (rs : List (List A)) : (a :: f).take w ++ spell w ((a :: f) :: rs) =
          (a :: f) ++ spell w rs := by simp [spell, ← List.append_assoc]
      change (( (a :: f).take w ++ spell w ((a :: f) :: (b ++ p :: after))).drop
        (spell w ((a :: f) :: b)).length).take p.length = p
      rw [join]
      have hl : (spell w ((a :: f) :: b)).length = (a :: f).length - w +
          (spell w b).length := by simp [spell]
      rw [hl, ← List.drop_drop, List.drop_append_of_le_length (Nat.sub_le _ _)]
      change ((lastWindow w (a :: f) ++ spell w (b ++ p :: after)).drop
        (spell w b).length).take p.length = p
      rw [last_cons a hn]
      exact ih hc

/-- Every actual phrase occurrence is the slice of the doubly padded text beginning at the
sum of the preceding phrase lengths minus their overlaps. Splitting the occurrence list,
rather than the dictionary, gives the correct start even for repeated values. Together with
`starts_eq_cuts` this identifies each observed word with the interval between consecutive
trigger starts extended by the width. -/
theorem phrase_eq_slice {A : Type*} [LinearOrder A] (w : ℕ) (r : List (WithBot A) → Bool)
    (t : List A) (before after : List (List (WithBot A))) (p : List (WithBot A))
    (h : phrases w r t = before ++ p :: after) :
    (((pad w ++ t.map WithBot.some ++ pad w).drop (before.flatMap (List.drop w)).length).take
      p.length) = p := by
  rw [← reconstruct w r t, decode_parse, h]
  exact Chain.slice before p after (h ▸ phrases_chain w r t)

end Cslib.Bioinformatics.Indexing.PrefixFreeParseOrder
