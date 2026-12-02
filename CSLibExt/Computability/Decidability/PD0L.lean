/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Data.Nat.Find
public import MathlibExt.Combinatorics.InfiniteWord.MorphicWord
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Push

/-!
# Periodically iterated morphisms

A nonempty cycle of CSLib word endomorphisms acts on a finite word one letter at a time.
Every iteration starts at phase zero. If the seed is a prefix of its image, the iterates
form an increasing chain. Its limit is a word on an initial segment of `ℕ`, represented
by `none` outside that segment. The segment can be empty, finite, or all of `ℕ`.
The source uses a finite alphabet; the construction also works over an arbitrary alphabet.

## References

* Jörg Endrullis and Dimitri Hendriks, *On Periodically Iterated Morphisms*,
  CSL-LICS 2014, https://doi.org/10.1145/2603088.2603152; arXiv:1207.2336v1,
  §1, Definition 1.1 and the following paragraph (D0L and CD0L), and Lemma 1.2.
-/

@[expose] public section

namespace Cslib.Decidability

variable {A : Type*} {p : ℕ} [NeZero p]

/-- **Cyclic substitution.** Starting at position `i` (zero by default), replace each letter
by its image under the free-monoid endomorphism indexed by its position modulo `p` and
concatenate the images in order. The empty word maps to the empty word and images may be empty.
The period `p` is positive. See Endrullis and Hendriks, Definition 1.1 and Lemma 1.2. -/
def cyclicSubst (h : Fin p → Language.Hom A A) (w : List A) (i : ℕ := 0) :
    List A :=
  match w with
  | [] => []
  | a :: w =>
    h ⟨i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ [a] ++
      cyclicSubst h w (i + 1)

/- Cyclic substitution on the empty word. -/
@[simp] theorem cyclicSubst_nil (h : Fin p → Language.Hom A A) (i : ℕ) :
    cyclicSubst h [] i = [] := rfl

/- Cyclic substitution on a cons advances the phase by one. -/
theorem cyclicSubst_cons (h : Fin p → Language.Hom A A) (a : A) (w : List A) (i : ℕ) :
    cyclicSubst h (a :: w) i =
      h ⟨i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ [a] ++
        cyclicSubst h w (i + 1) := rfl

/-- **Substitution preserves prefixes at a fixed phase.** Two words starting at the same
phase receive the same substitution on all their shared initial letters. -/
theorem cyclicSubst_prefix (h : Fin p → Language.Hom A A) {u v : List A}
    (huv : u <+: v) (i : ℕ) : cyclicSubst h u i <+: cyclicSubst h v i := by
  obtain ⟨w, rfl⟩ := huv
  induction u generalizing i with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, cyclicSubst_cons]
    exact (List.prefix_append_right_inj _).mpr (ih (i + 1))

/-- **PD0L system.** A positive period `p`, a cycle of `p` free-monoid endomorphisms
of the alphabet `A`, and a finite seed (possibly empty) that is a prefix of its phase-zero
cyclic substitution. Iteration always starts again at phase zero.

Source: Endrullis and Hendriks, *On Periodically Iterated Morphisms*, §1, Definition 1.1. -/
structure PD0L (A : Type*) (p : ℕ) [NeZero p] where
  /-- The endomorphism at each phase. -/
  morphism : Fin p → Language.Hom A A
  /-- The finite starting word. -/
  seed : List A
  /-- The first substitution extends the seed. -/
  seed_prefix : seed <+: cyclicSubst morphism seed

namespace PD0L

/-- **Finite approximants.** The `n`-th iterate applies the phase-zero substitution `n`
times to the seed, so the zeroth iterate is the seed itself. -/
def iterate (S : PD0L A p) (n : ℕ) : List A :=
  (fun w => cyclicSubst S.morphism w)^[n] S.seed

/- Computing the zeroth approximant. -/
@[simp] theorem iterate_zero (S : PD0L A p) : S.iterate 0 = S.seed := rfl

/-- **Computing the next approximant.** Apply phase-zero substitution to the previous iterate. -/
theorem iterate_succ (S : PD0L A p) (n : ℕ) :
    S.iterate (n + 1) = cyclicSubst S.morphism (S.iterate n) :=
  Function.iterate_succ_apply' _ _ _

/-- **Increasing prefixes.** Every earlier iterate is a prefix of every later iterate. -/
theorem iterate_prefix (S : PD0L A p) {m n : ℕ} (hmn : m ≤ n) :
    S.iterate m <+: S.iterate n := by
  have step (k : ℕ) : S.iterate k <+: S.iterate (k + 1) := by
    induction k with
    | zero => simpa only [iterate_succ, iterate_zero] using S.seed_prefix
    | succ k ih =>
      simpa only [iterate_succ S (k + 1), iterate_succ S k] using
        cyclicSubst_prefix S.morphism ih 0
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (step n)

/-- **Generated PD0L word.** A position uses the letter in the first iterate long enough
 to contain it, and is `none` if no iterate reaches it. The iterates agree on every position
 they share; the resulting word can be finite (including empty) or infinite.

Source: Endrullis and Hendriks, *On Periodically Iterated Morphisms*, §1, Definition 1.1. -/
noncomputable def word (S : PD0L A p) (i : ℕ) : Option A := by
  classical
  exact if h : ∃ k, i < (S.iterate k).length then (S.iterate (Nat.find h))[i]? else none

/-- **Letters of the limit.** If an iterate contains a position, its letter is the letter of
 the generated word there. -/
theorem word_eq_getElem (S : PD0L A p) {k i : ℕ} (hi : i < (S.iterate k).length) :
    S.word i = some (S.iterate k)[i] := by
  have h : ∃ k, i < (S.iterate k).length := ⟨k, hi⟩
  rw [word, dite_eq_left h, List.getElem?_eq_getElem (Nat.find_spec h)]
  exact congrArg some ((S.iterate_prefix (Nat.find_min' h hi)).getElem (Nat.find_spec h))

/-- **Absent positions.** A position is absent from the generated word exactly when it
is outside every iterate. -/
theorem word_eq_none_iff (S : PD0L A p) (i : ℕ) :
    S.word i = none ↔ ∀ k, (S.iterate k).length ≤ i := by
  constructor
  · intro h k
    by_contra! hi
    rw [S.word_eq_getElem hi] at h
    contradiction
  · intro h
    classical
    exact dite_eq_right (fun ⟨k, hk⟩ => (Nat.not_lt_of_ge (h k)) hk)

/-- **Productivity.** A PD0L system is productive if its generated word is infinite,
i.e. every natural-number position has a letter.

Source: Endrullis and Hendriks, *On Periodically Iterated Morphisms*, §1, Definition 1.1. -/
def Productive (S : PD0L A p) : Prop := ∀ i, S.word i ≠ none

/-- **Productivity criterion.** The generated word is infinite exactly when iterate lengths
are unbounded. -/
theorem productive_iff (S : PD0L A p) :
    S.Productive ↔ ∀ i, ∃ k, i < (S.iterate k).length := by
  classical
  simp only [Productive, ne_eq, S.word_eq_none_iff, not_forall, not_le]

/-- **Finite generation stabilizes.** If the generated word is not infinite, some iterate
is equal to all later iterates and its option-valued indexing is the generated word. -/
theorem exists_stable_iterate (S : PD0L A p) (h : ¬S.Productive) :
    ∃ k, (∀ n ≥ k, S.iterate n = S.iterate k) ∧ ∀ i, S.word i = (S.iterate k)[i]? := by
  classical
  rw [S.productive_iff] at h
  push Not at h
  obtain ⟨b, hb⟩ := h
  have hmax (t : ℕ) : (∀ n, (S.iterate n).length ≤ t) →
      ∃ k, ∀ n, (S.iterate n).length ≤ (S.iterate k).length := by
    induction t with
    | zero => exact fun ht => ⟨0, fun n => (ht n).trans (Nat.zero_le _)⟩
    | succ t ih =>
      intro ht
      by_cases he : ∃ k, (S.iterate k).length = t + 1
      · obtain ⟨k, hk⟩ := he
        exact ⟨k, fun n => hk ▸ ht n⟩
      · exact ih fun n => Nat.lt_succ_iff.mp (lt_of_le_of_ne (ht n) (fun e => he ⟨n, e⟩))
  obtain ⟨k, hk⟩ := hmax b hb
  refine ⟨k, fun n hn => ((S.iterate_prefix hn).eq_of_length_le (hk n)).symm, ?_⟩
  intro i
  by_cases hi : i < (S.iterate k).length
  · rw [S.word_eq_getElem hi, List.getElem?_eq_getElem hi]
  · rw [(S.word_eq_none_iff i).mpr (fun n => (hk n).trans (Nat.le_of_not_lt hi)),
      List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- **Erasing systems.** Some endomorphism in the cycle sends a letter to the empty word;
the letter is not required to occur in any iterate.

Source: Endrullis and Hendriks, *On Periodically Iterated Morphisms*, §1, Definition 1.1. -/
def Erasing (S : PD0L A p) : Prop :=
  ∃ (i : Fin p) (a : A), S.morphism i [a] = []

/- Detecting erasure of a single letter in a phase. -/
theorem erasing_iff (S : PD0L A p) :
    S.Erasing ↔ ∃ (i : Fin p) (a : A), cyclicSubst S.morphism [a] i = [] := by
  unfold Erasing
  refine exists_congr fun i => exists_congr fun a => ?_
  have hi : (⟨(i : ℕ) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ : Fin p) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [cyclicSubst_cons, cyclicSubst_nil, List.append_nil, hi]

/-- **Period-one substitution.** Every phase is the same when the period is one, so this
is the ordinary extension of a letter substitution to words. -/
theorem cyclicSubst_one (h : Fin 1 → Language.Hom A A) (w : List A) (i : ℕ) :
    cyclicSubst h w i = MetaMathlibExt.morphExtend (fun a => h 0 [a]) w := by
  induction w generalizing i with
  | nil => simp [MetaMathlibExt.morphExtend_nil]
  | cons a w ih =>
    have hi : (⟨i % 1, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne 1))⟩ : Fin 1) = 0 :=
      Subsingleton.elim _ _
    rw [cyclicSubst_cons, hi, ih, show a :: w = [a] ++ w from rfl,
      MetaMathlibExt.morphExtend_append, MetaMathlibExt.morphExtend_singleton]

/-- **D0L iterates.** The single-endomorphism case agrees at every iteration with the
ordinary morphic iteration, for any finite seed. -/
theorem iterate_one (S : PD0L A 1) (n : ℕ) :
    S.iterate n = MetaMathlibExt.morphIterate (fun a => S.morphism 0 [a])
      n S.seed := by
  induction n with
  | zero => rw [iterate_zero, MetaMathlibExt.morphIterate_zero]
  | succ n ih => rw [iterate_succ, cyclicSubst_one, ih, MetaMathlibExt.morphIterate_succ]

/-- **Ordinary infinite morphic limits.** For a period-one system seeded by `[a]`, its
word is the total word `w` exactly when `w` is an ordinary omega limit from `a` under the
single substitution. -/
theorem word_one_eq_some_iff (S : PD0L A 1) {a : A} (hs : S.seed = [a]) (w : ℕ → A) :
    (∀ i, S.word i = some (w i)) ↔
      MetaMathlibExt.IsOmegaLimit (fun b => S.morphism 0 [b]) a w := by
  have it (n : ℕ) := (S.iterate_one n).trans (congrArg _ hs)
  constructor
  · intro hw
    have hp := (S.productive_iff).mp (fun i => by simp [hw i])
    refine ⟨fun m => ?_, fun n i hi => ?_⟩
    · obtain ⟨k, hk⟩ := hp m
      exact ⟨k, by simpa only [← it k] using hk.le⟩
    · have h := S.word_eq_getElem (k := n) (i := i) (by simpa only [it n] using hi)
      rw [hw] at h
      simpa only [it n] using (Option.some.inj h).symm
  · rintro ⟨hg, hw⟩ i
    obtain ⟨k, hk⟩ := hg (i + 1)
    have hi : i < (S.iterate k).length := by simpa only [it k] using Nat.lt_of_succ_le hk
    rw [S.word_eq_getElem hi]
    exact congrArg some (by simpa only [it k] using hw k i (by simpa only [← it k] using hi))

/-- **Coded D0L words.** For source alphabet `A` and target alphabet `Γ`, the image of a
period-one limit under a letter-to-letter coding `c : A → Γ` is a morphic word (CD0L).
Coding preserves absent positions and hence preserves finiteness and length.

Source: Endrullis and Hendriks, *On Periodically Iterated Morphisms*, §1, paragraph after
Definition 1.1. -/
noncomputable def codedWord {B : Type*} (S : PD0L A 1) (c : A → B) (i : ℕ) : Option B :=
  (S.word i).map c

/-- **Letter of a coded word.** If an iterate contains the position, apply the coding to
that iterate's letter. -/
theorem codedWord_eq_getElem {B : Type*} (S : PD0L A 1) (c : A → B) {k i : ℕ}
    (hi : i < (S.iterate k).length) : S.codedWord c i = some (c (S.iterate k)[i]) := by
  simp [codedWord, S.word_eq_getElem hi]

/-- **Absent positions in a coded word.** Coding replaces letters but never erases one:
a position in the coded word is absent precisely when it is absent from every iterate. -/
theorem codedWord_eq_none_iff {B : Type*} (S : PD0L A 1) (c : A → B) (i : ℕ) :
    S.codedWord c i = none ↔ ∀ k, (S.iterate k).length ≤ i := by
  rw [codedWord, Option.map_eq_none_iff, S.word_eq_none_iff]

/-- **Existing infinite morphic words are coded D0L limits.** If an infinite word `w` is
morphic over a finite generating alphabet, its existing generator and coding give a
period-one system with a one-letter seed whose coded limit is `w` at every position. -/
theorem exists_codedWord_of_isMorphic {B : Type*} [Finite A] {u : ℕ → A} {c : A → B}
    {w : ℕ → B} (h : MetaMathlibExt.IsMorphic u c w) :
    ∃ S : PD0L A 1, ∀ i, S.codedWord c i = some (w i) := by
  obtain ⟨f, a, hp, hw⟩ := h.pure
  obtain ⟨tail, htail, -⟩ := hp
  let g : Language.Hom A A := Language.Hom.lift f
  have hg (b : A) : g [b] = f b := by
    simp [g, Language.Hom.lift_eq_flatMap]
  let S : PD0L A 1 :=
    { morphism := fun _ => g
      seed := [a]
      seed_prefix := by
        rw [cyclicSubst_cons, cyclicSubst_nil, List.append_nil, hg, htail]
        exact ⟨tail, rfl⟩ }
  have hu := (S.word_one_eq_some_iff rfl u).mpr (by simpa only [S, hg] using hw)
  exact ⟨S, fun i => by rw [codedWord, hu, h.coding_eq i]; rfl⟩

end PD0L
end Cslib.Decidability
