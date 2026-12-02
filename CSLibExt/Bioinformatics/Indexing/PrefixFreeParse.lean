/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Find

/-!
# Prefix-free parse of a text

A window length `w`, a set `E` of trigger strings over an alphabet `α`, and a text `T` over `α`
are fixed. The text is padded as `#T⊣^w` (`padded`), with a start symbol `#` and `w` copies of an
end symbol `⊣` (`Sym.start` and `Sym.stop`), which are not letters, and
`E′ = E ∪ {#, ⊣^w}` (`triggers`).

* `dictionary` is the dictionary `D`: the substrings `d` of `#T⊣^w` with exactly one proper
  prefix in `E′`, exactly one proper suffix in `E′`, and no other occurrence of an element of
  `E′`. The last condition counts occurrences: read for strings, it would admit `#aa` for
  `w = 1`, `E = {a}` and `T = aab` (the string `a` is its proper suffix and also occurs inside
  it), and then `#a` and `#aa` would both lie in `S`, which would not be prefix-free.
* `suffixSet` is the set `S` of the suffixes of length greater than `w` of elements of `D`.
* `prefixMap` is the map `f` that sends a string to the least element of `S` that is a prefix
  of it.
* `parse` is the parse `P`: the ranks in `D` of the elements of `D` occurring in `#T⊣^w`, from
  left to right.

For `0 < w` and every element of `E` of length `w`, `mem_dictionary_iff` shows that the elements
of `D` are the substrings of `#T⊣^w` that run from the start of an occurrence of an element of
`E′` to the end of the next one. Under these two hypotheses, for a linear order on the symbols in
which `#` and `⊣` are smaller than every letter, in either order, `prefixFreeParse_lemmas` proves
Lemmas 1–5 of the source, with `<` the lexicographic order, and that consecutive occurrences of
elements of `D` overlap in exactly `w` symbols. Of these, only Lemma 5 uses that `#` and `⊣` are
smallest, and Lemmas 1 and 3 use no order. No running time, single-scan or workspace bound is
claimed.

C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, *Prefix-free parsing for
building big BWTs*, Algorithms for Molecular Biology 14 (2019), 13, Section "Theory of prefix
free parsing", Lemmas 1–5.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.PrefixFreeParse

-- The symbols of a padded text over the alphabet `α`: the start symbol `#`, the end symbol `⊣`
-- and the letters of `α`.
inductive Sym (α : Type*) where
  | start : Sym α
  | stop : Sym α
  | letter : α → Sym α
  deriving DecidableEq

namespace Sym

variable {α : Type*}

-- The letters of a string over the padded alphabet, if all its symbols are letters.
def letters? : List (Sym α) → Option (List α)
  | [] => some []
  | letter a :: m => (letters? m).map (a :: ·)
  | _ :: _ => none

theorem letters?_eq_some_iff {m : List (Sym α)} {e : List α} :
    letters? m = some e ↔ m = e.map letter := by
  induction m generalizing e with
  | nil => cases e <;> simp [letters?]
  | cons c m ih =>
    cases c with
    | start => cases e <;> simp [letters?]
    | stop => cases e <;> simp [letters?]
    | letter a =>
      cases e with
      | nil => simp [letters?]
      | cons b e =>
        simp only [letters?, Option.map_eq_some_iff, List.map_cons, List.cons.injEq,
          letter.injEq]
        constructor
        · rintro ⟨e', he', rfl, rfl⟩
          exact ⟨rfl, ih.mp he'⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨e, ih.mpr rfl, rfl, rfl⟩

end Sym

open Sym

variable {α : Type*}

-- The padded text `#T⊣^w`.
def padded (w : ℕ) (T : List α) : List (Sym α) :=
  start :: (T.map letter ++ List.replicate w stop)

-- The trigger set `E′ = E ∪ {#, ⊣^w}`, as a set of strings over the padded alphabet.
def triggers (w : ℕ) (E : Set (List α)) : Set (List (Sym α)) :=
  {m | m = [start] ∨ m = List.replicate w stop ∨ ∃ e ∈ E, m = e.map letter}

theorem mem_triggers_iff_any {w : ℕ} {E : Set (List α)} [DecidablePred (· ∈ E)]
    {m : List (Sym α)} : m ∈ triggers w E ↔
      m = [start] ∨ m = List.replicate w stop ∨ (letters? m).any (fun e => decide (e ∈ E)) := by
  change (m = [start] ∨ m = List.replicate w stop ∨ ∃ e ∈ E, m = e.map letter) ↔ _
  simp only [Option.any_eq_true, decide_eq_true_eq, letters?_eq_some_iff]
  constructor
  · rintro (h | h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e, rfl, he⟩)
  · rintro (h | h | ⟨e, rfl, he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)

instance decidableMemTriggers [DecidableEq α] (w : ℕ) (E : Set (List α))
    [DecidablePred (· ∈ E)] : DecidablePred (· ∈ triggers w E) := fun _ =>
  decidable_of_iff _ mem_triggers_iff_any.symm

-- Conditions 2–4 of the dictionary, with condition 4 read for occurrences: `d` has exactly one
-- proper prefix in `E′`, exactly one proper suffix in `E′`, and every occurrence of an element
-- of `E′` in `d` is a proper prefix or a proper suffix of `d`.
def IsPhrase (w : ℕ) (E : Set (List α)) (d : List (Sym α)) : Prop :=
  (∃ k < d.length, d.take k ∈ triggers w E ∧
    ∀ k' < d.length, d.take k' ∈ triggers w E → k' = k) ∧
  (∃ k < d.length, d.drop (k + 1) ∈ triggers w E ∧
    ∀ k' < d.length, d.drop (k' + 1) ∈ triggers w E → k' = k) ∧
  ∀ i < d.length, ∀ j ≤ d.length, i ≤ j → (d.drop i).take (j - i) ∈ triggers w E →
    (i = 0 ∧ j < d.length) ∨ (0 < i ∧ j = d.length)

instance decidableIsPhrase [DecidableEq α] (w : ℕ) (E : Set (List α))
    [DecidablePred (· ∈ E)] : DecidablePred (IsPhrase w E) := fun _ =>
  @instDecidableAnd _ _ inferInstance <| @instDecidableAnd _ _ inferInstance <|
    @Nat.decidableBallLT _ _ fun _ _ => @Nat.decidableBallLE _ _ fun _ _ => inferInstance

/-- **Dictionary of the prefix-free parse of a text.** Let $w$ be a natural number, $E$ a set of
strings over an alphabet $\alpha$ and $T$ a text over $\alpha$, and let
$E' = E \cup \{\#, \dashv^w\}$, where $\#$ and $\dashv$ are two symbols that are not letters.
The dictionary $D$ is the set of all strings $d$ such that
1. $d$ is a substring of $\# T \dashv^w$;
2. exactly one proper prefix of $d$ is in $E'$;
3. exactly one proper suffix of $d$ is in $E'$;
4. every occurrence of an element of $E'$ in $d$ is a proper prefix or a proper suffix of $d$.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing". -/
def dictionary [DecidableEq α] (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)]
    (T : List α) : Finset (List (Sym α)) :=
  ((padded w T).tails.flatMap List.inits).toFinset.filter (IsPhrase w E)

/-- **Dictionary suffixes of the prefix-free parse of a text.** For a natural number $w$, a set
$E$ of strings over an alphabet $\alpha$ and a text $T$ over $\alpha$, the set $S$ of the
suffixes of length greater than $w$ of the elements of the dictionary of $T$ for the window
length $w$ and the trigger strings $E$.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing". -/
def suffixSet [DecidableEq α] (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)]
    (T : List α) : Finset (List (Sym α)) :=
  ((dictionary w E T).biUnion fun d => d.tails.toFinset).filter fun s => w < s.length

section Order

variable [DecidableEq α] [LinearOrder (Sym α)]

/-- **Prefix map of the prefix-free parse of a text.** Fix a natural number $w$, a set $E$ of
strings over an alphabet $\alpha$, a text $T$ over $\alpha$, and a linear order on the letters
together with the symbols $\#$ and $\dashv$; strings are compared lexicographically. The prefix
map $f$ sends a string $x$ to the least element of the set $S$ of dictionary suffixes of $T$ for
$w$ and $E$ that is a prefix of $x$, and to the empty string if no element of $S$ is a prefix of
$x$.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing". -/
def prefixMap (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)] (T : List α)
    (x : List (Sym α)) : List (Sym α) :=
  (((suffixSet w E T).sort).find? fun s => s <+: x).getD []

/-- **Phrase ranks of the prefix-free parse of a text.** Fix a natural number $w$, a set $E$ of
strings over an alphabet $\alpha$, a text $T$ over $\alpha$, and a linear order on the letters
together with the symbols $\#$ and $\dashv$; strings are compared lexicographically. The parse
$P$ lists, for the positions $i = 0, 1, \dots$ of $\# T \dashv^w$ from left to right at which
an element of the dictionary $D$ of $T$ for $w$ and $E$ occurs, the rank in $D$, counted from
$0$, of the least element of $D$ occurring at $i$.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing". -/
def parse (w : ℕ) (E : Set (List α)) [DecidablePred (· ∈ E)] (T : List α) : List ℕ :=
  (List.range (padded w T).length).filterMap fun i =>
    ((dictionary w E T).sort).findIdx? fun d => d <+: (padded w T).drop i

end Order

/-! ### The padded text and its trigger positions -/

section Positions

variable {w : ℕ} {E : Set (List α)} {T : List α}

@[simp] theorem length_padded (w : ℕ) (T : List α) :
    (padded w T).length = T.length + w + 1 := by
  simp [padded]

theorem drop_padded_succ (w : ℕ) (T : List α) (i : ℕ) :
    (padded w T).drop (i + 1) = (T.map letter ++ List.replicate w stop).drop i := rfl

theorem drop_padded_length (w : ℕ) (T : List α) :
    (padded w T).drop (T.length + 1) = List.replicate w stop := by
  rw [drop_padded_succ]
  simp

theorem start_not_mem_drop_padded {i : ℕ} (hi : 0 < i) : start ∉ (padded w T).drop i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [drop_padded_succ]
  intro h
  have := List.mem_of_mem_drop h
  simp at this

theorem eq_start_or_length_eq (hE : ∀ e ∈ E, e.length = w) {m : List (Sym α)}
    (hm : m ∈ triggers w E) : m = [start] ∨ m.length = w := by
  rcases hm with rfl | rfl | ⟨e, he, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (by simp)
  · exact Or.inr (by simp [hE e he])

theorem start_not_mem_of_ne {m : List (Sym α)} (hm : m ∈ triggers w E) (hne : m ≠ [start]) :
    start ∉ m := by
  rcases hm with rfl | rfl | ⟨e, he, rfl⟩
  · exact absurd rfl hne
  · simp
  · simp

-- An element of `E′` that starts at a position `i ≥ 1` of `#T⊣^w` has length `w`.
theorem length_eq_of_prefix_drop (hE : ∀ e ∈ E, e.length = w) {m : List (Sym α)}
    (hm : m ∈ triggers w E) {i : ℕ} (hi : 0 < i) (hp : m <+: (padded w T).drop i) :
    m.length = w := by
  rcases eq_start_or_length_eq hE hm with rfl | h
  · exact absurd (hp.subset List.mem_cons_self) (start_not_mem_drop_padded hi)
  · exact h

-- At most one element of `E′` starts at each position of `#T⊣^w`.
theorem trigger_eq_of_prefix (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {m m' : List (Sym α)} (hm : m ∈ triggers w E) (hm' : m' ∈ triggers w E) {i : ℕ}
    (h : m <+: (padded w T).drop i) (h' : m' <+: (padded w T).drop i) : m = m' := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [List.drop_zero] at h h'
    have key : ∀ {m : List (Sym α)}, m ∈ triggers w E → m <+: padded w T → m = [start] := by
      intro m hm hp
      by_contra hne
      have hlen : m.length = w := (eq_start_or_length_eq hE hm).resolve_left hne
      obtain ⟨c, m₀, rfl⟩ : ∃ c m₀, m = c :: m₀ :=
        List.exists_cons_of_length_pos (by omega)
      have hc : c = start := (List.cons_prefix_cons.mp hp).1
      exact start_not_mem_of_ne hm hne (hc ▸ List.mem_cons_self)
    rw [key hm h, key hm' h']
  · have hl := length_eq_of_prefix_drop hE hm hi h
    have hl' := length_eq_of_prefix_drop hE hm' hi h'
    exact (List.prefix_of_prefix_length_le h h' (by omega)).eq_of_length (by omega)

-- An element of `E′` starts at position `i` of `#T⊣^w`.
def IsCut (w : ℕ) (E : Set (List α)) (T : List α) (i : ℕ) : Prop :=
  ∃ m ∈ triggers w E, m <+: (padded w T).drop i

theorem isCut_zero : IsCut w E T 0 :=
  ⟨[start], Or.inl rfl, by simp [padded]⟩

theorem isCut_end : IsCut w E T (T.length + 1) :=
  ⟨List.replicate w stop, Or.inr (Or.inl rfl), by rw [drop_padded_length]⟩

theorem isCut_of_window {i : ℕ} (h : ((padded w T).drop i).take w ∈ triggers w E) :
    IsCut w E T i :=
  ⟨_, h, List.take_prefix _ _⟩

-- At a position `i ≥ 1`, the element of `E′` starting there is the window of length `w`.
theorem IsCut.window (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {i : ℕ} (h : IsCut w E T i)
    (hi : 0 < i) :
    ((padded w T).drop i).take w ∈ triggers w E ∧ i + w ≤ T.length + w + 1 := by
  obtain ⟨m, hm, hp⟩ := h
  have hl := length_eq_of_prefix_drop hE hm hi hp
  have hle := hp.length_le
  simp only [List.length_drop, length_padded] at hle
  refine ⟨?_, by omega⟩
  have hmt := (List.prefix_iff_eq_take.mp hp).symm
  rw [hl] at hmt
  rw [hmt]
  exact hm

theorem IsCut.le (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {i : ℕ} (h : IsCut w E T i) :
    i ≤ T.length + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · omega
  · have := (h.window hw hE hi).2
    omega

/-! ### Slices of the padded text -/

theorem take_slice (l : List (Sym α)) {p ℓ a : ℕ} (h : a ≤ ℓ) :
    ((l.drop p).take ℓ).take a = (l.drop p).take a := by
  rw [List.take_take, Nat.min_eq_left h]

theorem drop_slice (l : List (Sym α)) (p ℓ b : ℕ) :
    ((l.drop p).take ℓ).drop b = (l.drop (p + b)).take (ℓ - b) := by
  rw [List.drop_take, List.drop_drop]

theorem infix_slice (l : List (Sym α)) {p ℓ i j : ℕ} (hj : j ≤ ℓ) :
    (((l.drop p).take ℓ).drop i).take (j - i) = (l.drop (p + i)).take (j - i) := by
  rw [drop_slice, List.take_take, Nat.min_eq_left (by omega)]

theorem length_slice (l : List (Sym α)) {p ℓ : ℕ} (h : p + ℓ ≤ l.length) :
    ((l.drop p).take ℓ).length = ℓ := by
  simp only [List.length_take, List.length_drop]; omega

theorem length_take_drop_le (l : List (Sym α)) (p ℓ : ℕ) :
    ((l.drop p).take ℓ).length ≤ ℓ := by
  simp only [List.length_take]; omega

theorem slice_infix (l : List (Sym α)) (p ℓ : ℕ) : (l.drop p).take ℓ <:+: l :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem exists_slice_of_infix {d l : List (Sym α)} (h : d <:+: l) :
    ∃ p, p + d.length ≤ l.length ∧ d = (l.drop p).take d.length := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.length, by simp, by simp [List.append_assoc]⟩

/-! ### The dictionary in terms of trigger positions -/

-- The window of the padded text from `p` of length `ℓ` satisfies conditions 2–4 exactly when
-- an element of `E′` starts at `p`, one starts at the position `k > p` with `k + w = p + ℓ`,
-- and none starts strictly between.
theorem isPhrase_slice_iff (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {p ℓ : ℕ}
    (hpℓ : p + ℓ ≤ (padded w T).length) :
    IsPhrase w E (((padded w T).drop p).take ℓ) ↔
      IsCut w E T p ∧ ∃ k, p < k ∧ k + w = p + ℓ ∧ IsCut w E T k ∧
        ∀ q, p < q → q < k → ¬ IsCut w E T q := by
  have hN := length_padded w T
  set X := padded w T with hX
  have hlen : ((X.drop p).take ℓ).length = ℓ := length_slice X hpℓ
  constructor
  · rintro ⟨⟨k₀, hk₀, hpre, -⟩, ⟨k₁, hk₁, hsuf, -⟩, h4⟩
    rw [hlen] at hk₀ hk₁ h4
    rw [take_slice X hk₀.le] at hpre
    rw [drop_slice, show p + (k₁ + 1) = p + k₁ + 1 by omega] at hsuf
    have hsl := length_eq_of_prefix_drop hE hsuf (by omega) (List.take_prefix _ _)
    rw [length_slice X (by omega)] at hsl
    refine ⟨⟨_, hpre, List.take_prefix _ _⟩, p + k₁ + 1, by omega, by omega,
      ⟨_, hsuf, List.take_prefix _ _⟩, ?_⟩
    intro q hpq hqk hq
    have hwin := hq.window hw hE (by omega)
    have h := h4 (q - p) (by omega) (q - p + w) (by omega) (by omega)
    rw [infix_slice X (by omega), show p + (q - p) = q by omega,
      show q - p + w - (q - p) = w by omega] at h
    have := h hwin.1
    omega
  · rintro ⟨⟨m₀, hm₀, hp₀⟩, k, hpk, hkw, hk, hbetween⟩
    have hkwin := hk.window hw hE (by omega)
    have hm₀eq : (X.drop p).take m₀.length = m₀ := (List.prefix_iff_eq_take.mp hp₀).symm
    have hm₀len : m₀.length < ℓ := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have : m₀ = [start] :=
          trigger_eq_of_prefix hw hE hm₀ (Or.inl rfl) hp₀ (by simp [padded])
        subst this
        simp only [List.length_singleton]
        omega
      · have := length_eq_of_prefix_drop hE hm₀ hp hp₀
        omega
    -- A window of `X` that starts at `p` and is in `E′` is `m₀`.
    have uniq₀ : ∀ j ≤ ℓ, (X.drop p).take j ∈ triggers w E → j = m₀.length := by
      intro j hj hmem
      have := trigger_eq_of_prefix hw hE hmem hm₀ (List.take_prefix _ _) hp₀
      have hl := congrArg List.length this
      rw [length_slice X (by omega)] at hl
      exact hl
    refine ⟨⟨m₀.length, by rw [hlen]; exact hm₀len, ?_, ?_⟩,
      ⟨k - p - 1, by rw [hlen]; omega, ?_, ?_⟩, ?_⟩
    · rw [take_slice X hm₀len.le, hm₀eq]
      exact hm₀
    · intro k' hk' hmem
      rw [hlen] at hk'
      rw [take_slice X hk'.le] at hmem
      exact uniq₀ k' hk'.le hmem
    · rw [drop_slice, show p + (k - p - 1 + 1) = k by omega,
        show ℓ - (k - p - 1 + 1) = w by omega]
      exact hkwin.1
    · intro k' hk' hmem
      rw [hlen] at hk'
      rw [drop_slice] at hmem
      have hsl := length_eq_of_prefix_drop hE hmem (by omega) (List.take_prefix _ _)
      rw [length_slice X (by omega)] at hsl
      omega
    · rw [hlen]
      intro i hi j hj hij hmem
      rw [infix_slice X hj] at hmem
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [Nat.add_zero, Nat.sub_zero] at hmem
        have := uniq₀ j hj hmem
        omega
      · have hsl := length_eq_of_prefix_drop hE hmem (by omega) (List.take_prefix _ _)
        rw [length_slice X (by omega)] at hsl
        rcases hj.lt_or_eq with hjl | hjl
        · exact absurd ⟨_, hmem, List.take_prefix _ _⟩ (hbetween (p + i) (by omega) (by omega))
        · exact Or.inr ⟨hi0, hjl⟩

section Dictionary

variable [DecidableEq α] [DecidablePred (· ∈ E)]

theorem mem_dictionary {d : List (Sym α)} :
    d ∈ dictionary w E T ↔ d <:+: padded w T ∧ IsPhrase w E d := by
  simp only [dictionary, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap, List.mem_tails,
    List.mem_inits, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨⟨t, ht, hd⟩, hp⟩
    exact ⟨⟨t, hd, ht⟩, hp⟩
  · rintro ⟨⟨t, hd, ht⟩, hp⟩
    exact ⟨⟨t, ht, hd⟩, hp⟩

-- The elements of the dictionary are the substrings of `#T⊣^w` that run from the start of an
-- occurrence of an element of `E′` to the end of the next one.
theorem mem_dictionary_iff (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {d : List (Sym α)} :
    d ∈ dictionary w E T ↔ ∃ p k, IsCut w E T p ∧ p < k ∧ IsCut w E T k ∧
      (∀ q, p < q → q < k → ¬ IsCut w E T q) ∧ d = ((padded w T).drop p).take (k + w - p) := by
  rw [mem_dictionary]
  constructor
  · rintro ⟨hinf, hph⟩
    obtain ⟨p, hpl, hd⟩ := exists_slice_of_infix hinf
    rw [hd, isPhrase_slice_iff hw hE hpl] at hph
    obtain ⟨hp, k, hpk, hkw, hk, hb⟩ := hph
    refine ⟨p, k, hp, hpk, hk, hb, ?_⟩
    rw [hd, show k + w - p = d.length by omega]
  · rintro ⟨p, k, hp, hpk, hk, hb, rfl⟩
    have hkN := (hk.window hw hE (by omega)).2
    refine ⟨slice_infix _ _ _, ?_⟩
    rw [isPhrase_slice_iff hw hE (by simp; omega)]
    exact ⟨hp, k, hpk, by omega, hk, hb⟩

theorem mem_suffixSet {s : List (Sym α)} :
    s ∈ suffixSet w E T ↔ w < s.length ∧ ∃ d ∈ dictionary w E T, s <:+ d := by
  simp only [suffixSet, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_tails]
  constructor
  · rintro ⟨⟨d, hd, hs⟩, hw⟩
    exact ⟨hw, d, hd, hs⟩
  · rintro ⟨hw, d, hd, hs⟩
    exact ⟨⟨d, hd, hs⟩, hw⟩

-- The elements of `S` are the substrings of `#T⊣^w` that run from a position `p` to the end of
-- the first occurrence of an element of `E′` that starts after `p`.
theorem mem_suffixSet_iff (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {s : List (Sym α)} :
    s ∈ suffixSet w E T ↔ ∃ p k, p < k ∧ IsCut w E T k ∧
      (∀ q, p < q → q < k → ¬ IsCut w E T q) ∧ s = ((padded w T).drop p).take (k + w - p) := by
  rw [mem_suffixSet]
  constructor
  · rintro ⟨hs, d, hd, hsd⟩
    have hsle := hsd.length_le
    obtain ⟨o, k, -, hok, hk, hb, rfl⟩ := (mem_dictionary_iff hw hE).mp hd
    have hkN := (hk.window hw hE (by omega)).2
    have hlen : (((padded w T).drop o).take (k + w - o)).length = k + w - o :=
      length_slice _ (by simp; omega)
    rw [hlen] at hsle
    rw [List.suffix_iff_eq_drop, hlen, drop_slice] at hsd
    refine ⟨o + (k + w - o - s.length), k, by omega, hk,
      fun q h1 h2 => hb q (by omega) h2, ?_⟩
    rw [show k + w - (o + (k + w - o - s.length)) = k + w - o - (k + w - o - s.length) by omega]
    exact hsd
  · rintro ⟨p, k, hpk, hk, hb, rfl⟩
    classical
    have hkN := (hk.window hw hE (by omega)).2
    have ho : IsCut w E T (Nat.findGreatest (IsCut w E T) p) :=
      Nat.findGreatest_spec (Nat.zero_le p) isCut_zero
    have hop : Nat.findGreatest (IsCut w E T) p ≤ p := Nat.findGreatest_le p
    set o := Nat.findGreatest (IsCut w E T) p with ho_def
    refine ⟨by rw [length_slice _ (by simp; omega)]; omega,
      ((padded w T).drop o).take (k + w - o),
      (mem_dictionary_iff hw hE).mpr ⟨o, k, ho, by omega, hk, fun q h1 h2 => ?_, rfl⟩, ?_⟩
    · by_cases hq : q ≤ p
      · exact Nat.findGreatest_is_greatest h1 hq
      · exact hb q (by omega) h2
    · rw [List.suffix_iff_eq_drop, length_slice _ (by simp; omega),
        length_slice _ (by simp; omega), drop_slice,
        show o + (k + w - o - (k + w - p)) = p by omega,
        show k + w - o - (k + w - o - (k + w - p)) = k + w - p by omega]

/-! ### Lemmas 1–4 -/

-- Lemma 1: `S` is prefix-free.
theorem suffixSet_prefix_free (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {s s' : List (Sym α)} (hs : s ∈ suffixSet w E T) (hs' : s' ∈ suffixSet w E T)
    (h : s <+: s') : s = s' := by
  obtain ⟨p, k, hpk, hk, -, rfl⟩ := (mem_suffixSet_iff hw hE).mp hs
  obtain ⟨p', k', hpk', hk', hb', rfl⟩ := (mem_suffixSet_iff hw hE).mp hs'
  have hkN := (hk.window hw hE (by omega)).2
  have hkN' := (hk'.window hw hE (by omega)).2
  have hN := length_padded w T
  set X := padded w T with hX
  have hl : ((X.drop p).take (k + w - p)).length = k + w - p := length_slice _ (by omega)
  have hl' : ((X.drop p').take (k' + w - p')).length = k' + w - p' :=
    length_slice _ (by omega)
  by_contra hne
  have hlt : k + w - p < k' + w - p' := by
    have := h.length_le
    rw [hl, hl'] at this
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (h.eq_of_length (by rw [hl, hl', h1])) hne
  have hs_eq : (X.drop p).take (k + w - p) = (X.drop p').take (k + w - p) := by
    have := List.prefix_iff_eq_take.mp h
    rwa [hl, take_slice _ hlt.le] at this
  have e1 := drop_slice X p (k + w - p) (k + w - p - w)
  have e2 := drop_slice X p' (k + w - p) (k + w - p - w)
  rw [hs_eq, e2, show p + (k + w - p - w) = k by omega,
    show k + w - p - (k + w - p - w) = w by omega] at e1
  have hcut : IsCut w E T (p' + (k + w - p - w)) := by
    apply isCut_of_window
    rw [e1]
    exact (hk.window hw hE (by omega)).1
  exact hb' _ (by omega) (by omega) hcut

-- Lemma 3: every suffix of `#T⊣^w` longer than `w` has exactly one prefix in `S`.
theorem existsUnique_prefix_mem_suffixSet (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {x : List (Sym α)} (hx : x <:+ padded w T) (hxw : w < x.length) :
    ∃! s, s ∈ suffixSet w E T ∧ s <+: x := by
  classical
  have hN := length_padded w T
  have hxd : x = (padded w T).drop ((padded w T).length - x.length) :=
    List.suffix_iff_eq_drop.mp hx
  have hxl : x.length ≤ (padded w T).length := hx.length_le
  set p := (padded w T).length - x.length with hp_def
  have hp : p < T.length + 1 := by omega
  have hex : ∃ k, p < k ∧ IsCut w E T k := ⟨T.length + 1, hp, isCut_end⟩
  obtain ⟨hpk, hk⟩ := Nat.find_spec hex
  have hmin : ∀ q, p < q → q < Nat.find hex → ¬ IsCut w E T q :=
    fun q h1 h2 hq => Nat.find_min hex h2 ⟨h1, hq⟩
  have hmem : ((padded w T).drop p).take (Nat.find hex + w - p) ∈ suffixSet w E T :=
    (mem_suffixSet_iff hw hE).mpr ⟨p, Nat.find hex, hpk, hk, hmin, rfl⟩
  have hpre : ((padded w T).drop p).take (Nat.find hex + w - p) <+: x := by
    rw [hxd]
    exact List.take_prefix _ _
  refine ⟨_, ⟨hmem, hpre⟩, ?_⟩
  rintro s' ⟨hs', hs'x⟩
  rcases List.prefix_or_prefix_of_prefix hs'x hpre with h | h
  · exact suffixSet_prefix_free hw hE hs' hmem h
  · exact (suffixSet_prefix_free hw hE hmem hs' h).symm

theorem mem_suffixSet_of_mem_dictionary (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {d : List (Sym α)} (hd : d ∈ dictionary w E T) : d ∈ suffixSet w E T := by
  refine mem_suffixSet.mpr ⟨?_, d, hd, List.suffix_refl d⟩
  obtain ⟨p, k, -, hpk, hk, -, rfl⟩ := (mem_dictionary_iff hw hE).mp hd
  have := (hk.window hw hE (by omega)).2
  rw [length_slice _ (by simp; omega)]
  omega

-- At most one element of the dictionary occurs at each position of `#T⊣^w`.
theorem eq_of_prefix_of_mem_dictionary (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {d d' : List (Sym α)} (hd : d ∈ dictionary w E T) (hd' : d' ∈ dictionary w E T) {i : ℕ}
    (h : d <+: (padded w T).drop i) (h' : d' <+: (padded w T).drop i) : d = d' := by
  have hs := mem_suffixSet_of_mem_dictionary hw hE hd
  have hs' := mem_suffixSet_of_mem_dictionary hw hE hd'
  rcases List.prefix_or_prefix_of_prefix h h' with h1 | h1
  · exact suffixSet_prefix_free hw hE hs hs' h1
  · exact (suffixSet_prefix_free hw hE hs' hs h1).symm

-- An element of the dictionary occurring at position `i` runs from `i` to the end of the next
-- occurrence of an element of `E′`.
theorem isCut_of_prefix_of_mem_dictionary (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {d : List (Sym α)} (hd : d ∈ dictionary w E T) {i : ℕ} (h : d <+: (padded w T).drop i) :
    IsCut w E T i ∧ ∃ k, i < k ∧ k + w = i + d.length ∧ IsCut w E T k ∧
      ∀ q, i < q → q < k → ¬ IsCut w E T q := by
  have hph := (mem_dictionary.mp hd).2
  have hpos : 0 < d.length := by
    obtain ⟨⟨k₀, hk₀, -⟩, -⟩ := hph
    omega
  have hdi : d = ((padded w T).drop i).take d.length := List.prefix_iff_eq_take.mp h
  have hlen : i + d.length ≤ (padded w T).length := by
    have := h.length_le
    simp only [List.length_drop] at this
    omega
  rw [hdi, isPhrase_slice_iff hw hE hlen] at hph
  exact hph

-- Consecutive occurrences of elements of the dictionary overlap in exactly `w` symbols.
theorem add_eq_of_consecutive (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {d d' : List (Sym α)} (hd : d ∈ dictionary w E T) (hd' : d' ∈ dictionary w E T) {i i' : ℕ}
    (h : d <+: (padded w T).drop i) (h' : d' <+: (padded w T).drop i') (hii' : i < i')
    (hbetween : ∀ q, i < q → q < i' → ∀ d'' ∈ dictionary w E T, ¬ d'' <+: (padded w T).drop q) :
    i' + w = i + d.length := by
  classical
  obtain ⟨-, k, hik, hkw, hk, hb⟩ := isCut_of_prefix_of_mem_dictionary hw hE hd h
  obtain ⟨hi', -⟩ := isCut_of_prefix_of_mem_dictionary hw hE hd' h'
  have hki' : k ≤ i' := by
    by_contra hlt
    exact hb i' hii' (by omega) hi'
  rcases hki'.lt_or_eq with hlt | heq
  · exfalso
    have hi'le := hi'.le hw hE
    have hex : ∃ c, k < c ∧ IsCut w E T c := ⟨T.length + 1, by omega, isCut_end⟩
    obtain ⟨hkc, hc⟩ := Nat.find_spec hex
    have hcmin : ∀ q, k < q → q < Nat.find hex → ¬ IsCut w E T q :=
      fun q h1 h2 hq => Nat.find_min hex h2 ⟨h1, hq⟩
    have hmem : ((padded w T).drop k).take (Nat.find hex + w - k) ∈ dictionary w E T :=
      (mem_dictionary_iff hw hE).mpr ⟨k, Nat.find hex, hk, hkc, hc, hcmin, rfl⟩
    exact hbetween k hik hlt _ hmem (List.take_prefix _ _)
  · omega

section Order

variable [LinearOrder (Sym α)]

-- Lemma 2: the order of two elements of `S` survives any continuations.
theorem append_lt_append_of_mem_suffixSet (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    {s s' : List (Sym α)} (hs : s ∈ suffixSet w E T) (hs' : s' ∈ suffixSet w E T)
    (h : s < s') (x x' : List (Sym α)) : s ++ x < s' ++ x' :=
  List.append_lt_append_of_lt_of_not_prefix h fun hp => by
    rw [suffixSet_prefix_free hw hE hs hs' hp] at h
    exact lt_irrefl _ h

theorem prefixMap_mem (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {x : List (Sym α)}
    (hx : x <:+ padded w T) (hxw : w < x.length) :
    prefixMap w E T x ∈ suffixSet w E T ∧ prefixMap w E T x <+: x := by
  obtain ⟨s, ⟨hs, hsx⟩, -⟩ := existsUnique_prefix_mem_suffixSet hw hE hx hxw
  unfold prefixMap
  cases hf : ((suffixSet w E T).sort).find? (fun s => s <+: x) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hsx) (hf s ((Finset.mem_sort _).mpr hs))
  | some s' =>
    simp only [Option.getD_some]
    exact ⟨(Finset.mem_sort _).mp (List.mem_of_find?_eq_some hf),
      by simpa using List.find?_some hf⟩

-- Lemma 4: comparing the prefixes in `S` orders the suffixes.
theorem lt_of_prefixMap_lt (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) {x x' : List (Sym α)}
    (hx : x <:+ padded w T) (hx' : x' <:+ padded w T) (hxw : w < x.length)
    (hxw' : w < x'.length) (h : prefixMap w E T x < prefixMap w E T x') : x < x' := by
  obtain ⟨hm, u, hu⟩ := prefixMap_mem hw hE hx hxw
  obtain ⟨hm', u', hu'⟩ := prefixMap_mem hw hE hx' hxw'
  rw [← hu, ← hu']
  exact append_lt_append_of_mem_suffixSet hw hE hm hm' h u u'

end Order

end Dictionary

/-! ### Lemma 5 -/

-- The strings `T[i..n−1]⊣^w` for `i < n`, and `#T⊣^w` for `i = n`, where `n = |T|`.
def paddedSuffix (w : ℕ) (T : List α) (i : ℕ) : List (Sym α) :=
  if i < T.length then (T.drop i).map letter ++ List.replicate w stop else padded w T

section Sorting

open Cslib.Algorithms.Lean.SuffixArray

theorem suffix_map_letter_append_stop {T : List α} {i : ℕ} (hi : i ≤ T.length) :
    suffix (T.map letter ++ [stop]) i = (T.drop i).map letter ++ [stop] := by
  simp only [suffix]
  rw [List.drop_append_of_le_length (by simpa using hi), List.map_drop]

variable [LinearOrder (Sym α)]

theorem map_letter_append_replicate_lt_iff (hstop : ∀ a : α, (stop : Sym α) < letter a) (w : ℕ)
    (u v : List α) :
    u.map letter ++ List.replicate w stop < v.map letter ++ List.replicate w stop ↔
      u.map letter ++ [stop] < v.map letter ++ [stop] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v =>
      cases w with
      | zero => simp [List.cons_lt_cons_iff, hstop b]
      | succ w => simp [List.replicate_succ, List.cons_lt_cons_iff, hstop b]
  | cons a u ih =>
    cases v with
    | nil =>
      cases w with
      | zero => simp [List.cons_lt_cons_iff, not_lt.2 (hstop a).le]
      | succ w => simp [List.replicate_succ, List.cons_lt_cons_iff, not_lt.2 (hstop a).le]
    | cons b v => simp [List.cons_lt_cons_iff, ih]

theorem paddedSuffix_lt_iff (hstart : ∀ a : α, (start : Sym α) < letter a)
    (hstop : ∀ a : α, (stop : Sym α) < letter a)
    {w : ℕ} {T : List α} {i j : ℕ} (hi : i ≤ T.length) (hj : j ≤ T.length) :
    paddedSuffix w T i < paddedSuffix w T j ↔
      suffix (T.map letter ++ [stop]) i < suffix (T.map letter ++ [stop]) j := by
  rw [suffix_map_letter_append_stop hi, suffix_map_letter_append_stop hj]
  have hcons : ∀ {i}, i < T.length → ∃ a u, T.drop i = a :: u := fun {i} hi =>
    List.exists_cons_of_ne_nil (by simp; omega)
  rcases hi.lt_or_eq with hi | rfl <;> rcases hj.lt_or_eq with hj | rfl
  · simp only [paddedSuffix, hi, hj, ↓reduceIte]
    exact map_letter_append_replicate_lt_iff hstop w _ _
  · obtain ⟨a, u, hu⟩ := hcons hi
    simp [paddedSuffix, hi, hu, padded, List.cons_lt_cons_iff, not_lt.2 (hstart a).le,
      not_lt.2 (hstop a).le]
  · obtain ⟨b, v, hv⟩ := hcons hj
    simp [paddedSuffix, hj, hv, padded, List.cons_lt_cons_iff, hstart b, hstop b]
  · simp

-- Lemma 5: a permutation of `0, …, n` sorts `T[0..n−1]⊣^w, …, T[n−1]⊣^w, #T⊣^w` exactly when it
-- is the suffix array of `T⊣`.
theorem pairwise_paddedSuffix_iff_eq_suffixArray (hstart : ∀ a : α, (start : Sym α) < letter a)
    (hstop : ∀ a : α, (stop : Sym α) < letter a) {w : ℕ} {T : List α} {σ : List ℕ}
    (hσ : σ.Perm (List.range (T.length + 1))) :
    (σ.map (paddedSuffix w T)).Pairwise (· < ·) ↔
      σ = suffixArray (T.map letter ++ [stop]) := by
  set T' := T.map letter ++ [stop] with hT'
  have hlen : T'.length = T.length + 1 := by simp [T']
  have hsa : (suffixArray T').Perm (List.range (T.length + 1)) := by
    rw [← hlen]
    exact suffixArray_perm T'
  have bound : ∀ {τ : List ℕ}, τ.Perm (List.range (T.length + 1)) → ∀ i ∈ τ, i ≤ T.length :=
    fun hτ i hi => Nat.lt_succ_iff.mp (List.mem_range.mp (hτ.subset hi))
  have transfer : ∀ {τ : List ℕ}, τ.Perm (List.range (T.length + 1)) →
      ((τ.map (paddedSuffix w T)).Pairwise (· < ·) ↔ (τ.map (suffix T')).Pairwise (· < ·)) := by
    intro τ hτ
    rw [List.pairwise_map, List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun ha hb =>
      paddedSuffix_lt_iff hstart hstop (bound hτ _ ha) (bound hτ _ hb)
  have hsorted : ((suffixArray T').map (suffix T')).Pairwise (· < ·) := by
    have h := pairwise_suffix_suffixArray T'
    rw [List.pairwise_map] at h ⊢
    refine (h.and (suffixArray_nodup T')).imp_of_mem fun {a b} ha hb hab => ?_
    refine lt_of_le_of_ne hab.1 fun he => hab.2 ?_
    have hl := congrArg List.length he
    have ha' := mem_suffixArray_iff.mp ha
    have hb' := mem_suffixArray_iff.mp hb
    simp only [suffix_length] at hl
    omega
  constructor
  · intro h
    rw [transfer hσ, List.pairwise_map] at h
    rw [List.pairwise_map] at hsorted
    exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
      h hsorted (hσ.trans hsa.symm)
  · rintro rfl
    exact (transfer hsa).mpr hsorted

end Sorting

end Positions

/-! ### The lemmas of prefix-free parsing -/

section Main

open Cslib.Algorithms.Lean.SuffixArray

variable [DecidableEq α] [LinearOrder (Sym α)] {w : ℕ} {E : Set (List α)}
  [DecidablePred (· ∈ E)] {T : List α}

/-- **Lemmas of prefix-free parsing.** Let $w \ge 1$, let $E$ be a set of strings of length $w$
over an alphabet $\alpha$, let $T$ be a text of length $n$ over $\alpha$, and order the letters
together with the symbols $\#$ and $\dashv$ linearly, with $\#$ and $\dashv$ smaller than every
letter; strings are compared lexicographically. Let $D$, $S$ and $f$ be the dictionary, the set of
dictionary suffixes and the prefix map of $T$ for the window length $w$ and the trigger strings
$E$. Then
1. $S$ is prefix-free: if $s, s' \in S$ and $s$ is a prefix of $s'$, then $s = s'$;
2. if $s, s' \in S$ and $s < s'$, then $s x < s' x'$ for all strings $x, x'$;
3. every suffix $x$ of $\# T \dashv^w$ with $|x| > w$ has exactly one prefix in $S$, namely
   $f(x)$;
4. for such suffixes $x, x'$, if $f(x) < f(x')$ then $x < x'$;
5. a list that is a permutation of $0, 1, \dots, n$ lists the strings
   $T[0..n-1] \dashv^w, \dots, T[n-1] \dashv^w, \# T \dashv^w$ in increasing order if and only if
   it is the suffix array of $T \dashv$.

Moreover, every element of $D$ lies in $S$, so it is longer than $w$; at most one element of $D$
occurs at each position of $\# T \dashv^w$; and if elements $d$ and $d'$ of $D$ occur at
positions $i < i'$ of $\# T \dashv^w$ and no element of $D$ occurs strictly between, then
$i' + w = i + |d|$: the occurrence of $d'$ starts $w$ symbols before the occurrence of $d$ ends,
so the two overlap in exactly $w$ symbols.

Source: C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free
parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory
of prefix free parsing", Lemmas 1–5. -/
theorem prefixFreeParse_lemmas (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w)
    (hstart : ∀ a : α, (start : Sym α) < letter a) (hstop : ∀ a : α, (stop : Sym α) < letter a) :
    (∀ s ∈ suffixSet w E T, ∀ s' ∈ suffixSet w E T, s <+: s' → s = s') ∧
    (∀ s ∈ suffixSet w E T, ∀ s' ∈ suffixSet w E T, s < s' → ∀ x x', s ++ x < s' ++ x') ∧
    (∀ x, x <:+ padded w T → w < x.length →
      ∀ s, s ∈ suffixSet w E T ∧ s <+: x ↔ s = prefixMap w E T x) ∧
    (∀ x x', x <:+ padded w T → x' <:+ padded w T → w < x.length → w < x'.length →
      prefixMap w E T x < prefixMap w E T x' → x < x') ∧
    (∀ σ : List ℕ, σ.Perm (List.range (T.length + 1)) →
      ((σ.map (paddedSuffix w T)).Pairwise (· < ·) ↔
        σ = suffixArray (T.map letter ++ [stop]))) ∧
    (∀ d ∈ dictionary w E T, d ∈ suffixSet w E T) ∧
    (∀ i, ∀ d ∈ dictionary w E T, ∀ d' ∈ dictionary w E T,
      d <+: (padded w T).drop i → d' <+: (padded w T).drop i → d = d') ∧
    (∀ i i', ∀ d ∈ dictionary w E T, ∀ d' ∈ dictionary w E T,
      d <+: (padded w T).drop i → d' <+: (padded w T).drop i' → i < i' →
      (∀ q, i < q → q < i' → ∀ d'' ∈ dictionary w E T, ¬ d'' <+: (padded w T).drop q) →
      i' + w = i + d.length) := by
  refine ⟨fun s hs s' hs' h => suffixSet_prefix_free hw hE hs hs' h,
    fun s hs s' hs' h x x' => append_lt_append_of_mem_suffixSet hw hE hs hs' h x x',
    fun x hx hxw s => ?_,
    fun x x' hx hx' hxw hxw' h => lt_of_prefixMap_lt hw hE hx hx' hxw hxw' h,
    fun σ hσ => pairwise_paddedSuffix_iff_eq_suffixArray hstart hstop hσ,
    fun d hd => mem_suffixSet_of_mem_dictionary hw hE hd,
    fun i d hd d' hd' h h' => eq_of_prefix_of_mem_dictionary hw hE hd hd' h h',
    fun i i' d hd d' hd' h h' hii' hb => add_eq_of_consecutive hw hE hd hd' h h' hii' hb⟩
  obtain ⟨t, ht, huniq⟩ := existsUnique_prefix_mem_suffixSet hw hE hx hxw
  have hf := prefixMap_mem hw hE hx hxw
  constructor
  · intro hs
    rw [huniq s hs, huniq _ hf]
  · rintro rfl
    exact hf

end Main

end Cslib.Bioinformatics.Indexing.PrefixFreeParse
