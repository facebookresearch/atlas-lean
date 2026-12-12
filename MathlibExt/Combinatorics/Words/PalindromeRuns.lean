/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Destutter
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.List.SplitBy

/-!
# Palindromes via maximal constant runs

Mathlib's `List.splitBy` with equality supplies the maximal blocks. Keeping one letter and a
positive multiplicity for each block gives a reversible code, including for the empty word.
-/

@[expose] public section

namespace List

variable {α : Type*}

/-- **Run descriptors in word order.** For a finite word $w$ over an alphabet with decidable
equality, record the letter and length of each maximal constant block in order. The empty word
has an empty code. No default letter or ordering of the alphabet is required.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16(a), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a
recursive contraction retaining one copy per run. The length-tagged run descriptor is defined
here. -/
def runCode [DecidableEq α] (w : List α) : List (α × ℕ) :=
  (w.splitBy (· == ·)).filterMap fun g => g.head?.map fun a => (a, g.length)

private abbrev block (p : α × ℕ) := List.replicate p.2 p.1
private abbrev positive (ps : List (α × ℕ)) := ∀ p ∈ ps, 0 < p.2
private abbrev separated (ps : List (α × ℕ)) := (ps.map Prod.fst).IsChain (· ≠ ·)

private theorem repeatedBlocks [DecidableEq α] (w : List α) :
    (runCode w).map block = w.splitBy (· == ·) := by
  rw [runCode, map_filterMap]
  refine (filterMap_congr (g := some) ?_).trans filterMap_some
  intro g hg
  have hc : g.IsChain (· = ·) := by simpa using isChain_of_mem_splitBy hg
  cases g with
  | nil => exact (nil_notMem_splitBy _ _ hg).elim
  | cons a l =>
    have tail := isChain_cons_eq_iff_eq_replicate.mp hc
    simpa [block, replicate_succ] using congrArg (fun t => some (a :: t)) tail.symm

private theorem codePositive [DecidableEq α] (w : List α) : positive (runCode w) := by
  intro p hp
  obtain ⟨g, hg, eq⟩ := mem_filterMap.mp hp
  cases g with
  | nil => exact (nil_notMem_splitBy _ _ hg).elim
  | cons a l => simp at eq; subst p; simp

private abbrev Boundary [DecidableEq α] (g h : List α) : Prop :=
  ∃ hg hh, (g.getLast hg == h.head hh) = false

private theorem boundaries [DecidableEq α] {ps : List (α × ℕ)} (hp : positive ps) :
    (ps.map block).IsChain Boundary ↔ separated ps := by
  simp only [separated, isChain_map]
  constructor
  · apply IsChain.imp
    rintro p q ⟨_, _, h⟩
    simpa [block] using h
  · apply IsChain.imp_of_mem_imp
    intro p q h₁ h₂ h
    have nonempty (x : α × ℕ) (hx : x ∈ ps) : block x ≠ [] := by
      simpa using (hp x hx).ne'
    exact ⟨nonempty p h₁, nonempty q h₂, by simpa [block] using h⟩

/-- **Unique positive run factorization.** For a finite word $w$ over an alphabet with decidable
equality, a list of letter–count pairs is its run code exactly when all counts are positive,
neighbors have different letters, and writing the specified copies in sequence gives $w$.
These conditions also characterize the code of the empty word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16, p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise introduces
contraction and asks about its properties, not unique factorization of positive-length runs. The
uniqueness result is proved here using Mathlib’s split-by-equality characterization. -/
theorem runCode_eq_iff [DecidableEq α] (w : List α) (ps : List (α × ℕ)) :
    w.runCode = ps ↔ (∀ p ∈ ps, 0 < p.2) ∧ (ps.map Prod.fst).IsChain (· ≠ ·) ∧
      ps.flatMap (fun p => replicate p.2 p.1) = w := by
  constructor
  · rintro rfl
    have hg := repeatedBlocks w
    refine ⟨codePositive w, (boundaries (codePositive w)).mp ?_, ?_⟩
    · rw [hg]; exact isChain_getLast_head_splitBy _ _
    · simp [flatMap_def, hg]
  · rintro ⟨hp, hs, rfl⟩
    have groups : (ps.map block).flatten.splitBy (· == ·) = ps.map block := by
      apply splitBy_flatten
      · rintro he
        obtain ⟨p, h, eq⟩ := mem_map.mp he
        have := hp p h
        simp [block] at eq; omega
      · intro g hg
        obtain ⟨p, _, rfl⟩ := mem_map.mp hg
        exact isChain_replicate_of_rel p.2 (by simp)
      · exact (boundaries hp).mpr hs
    rw [runCode, flatMap_def, groups, filterMap_map]
    refine (filterMap_congr (g := some) ?_).trans filterMap_some
    rintro ⟨a, n⟩ h
    have hn := hp _ h
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n => simp [block, replicate_succ]

private theorem specs [DecidableEq α] (w : List α) :
    positive w.runCode ∧ separated w.runCode ∧ w.runCode.flatMap block = w :=
  (runCode_eq_iff w w.runCode).mp rfl

/-- **Reversal reverses the run code.** For every finite word over an alphabet with decidable
equality, reading it backwards gives the same letter–length pairs in reverse order. A length
counts the consecutive occurrences in that maximal block, not every occurrence of its letter.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16(c), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The question concerns
reversal of the contracted letters. Reversal of the complete letter–length list is proved here. -/
theorem runCode_reverse [DecidableEq α] (w : List α) :
    w.reverse.runCode = w.runCode.reverse := by
  obtain ⟨hp, hs, hw⟩ := specs w
  apply (runCode_eq_iff _ _).mpr
  refine ⟨fun p h => hp p (mem_reverse.mp h), ?_, ?_⟩
  · rw [map_reverse, isChain_reverse]
    exact hs.imp fun {_ _} h => Ne.symm h
  · simpa [reverse_flatMap, Function.comp_def] using congrArg List.reverse hw

private theorem skipCopies [DecidableEq α] (a : α) (n : ℕ) (tail : List α) :
    (replicate n a ++ tail).destutter' (· ≠ ·) a = tail.destutter' (· ≠ ·) a := by
  induction n with
  | zero => simp
  | succ n ih => simpa [replicate_succ, destutter'_cons] using ih

private theorem contractTail [DecidableEq α] {ps : List (α × ℕ)} (hp : positive ps) (prev : α) :
    (ps.flatMap block).destutter' (· ≠ ·) prev = (ps.map Prod.fst).destutter' (· ≠ ·) prev := by
  induction ps generalizing prev with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, _ | n⟩ := p
    · exact (Nat.lt_irrefl 0 (hp _ mem_cons_self)).elim
    have tail := ih (fun q h => hp q (mem_cons_of_mem _ h))
    by_cases eq : prev = a
    · subst prev; simp [block, replicate_succ, skipCopies, tail]
    · simp [block, replicate_succ, eq, skipCopies, tail]

/-- **The symbol projection is run contraction.** For a finite word over an alphabet with
decidable equality, keeping just the letters from its maximal run descriptors agrees with
contracting each run: adjacent repetitions contribute only one letter.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16(a), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a
recursive definition of contraction. Its identification here with the letter projection of the run
code is proved here. -/
theorem runCode_letters [DecidableEq α] (w : List α) :
    w.runCode.map Prod.fst = w.destutter (· ≠ ·) := by
  obtain ⟨hp, hs, hw⟩ := specs w
  calc
    _ = (w.runCode.map Prod.fst).destutter (· ≠ ·) := (destutter_of_isChain _ _ hs).symm
    _ = (w.runCode.flatMap block).destutter (· ≠ ·) := by
      generalize he : w.runCode = ps at hp ⊢
      cases ps with
      | nil => rfl
      | cons p ps =>
        obtain ⟨a, _ | n⟩ := p
        · exact (Nat.lt_irrefl 0 (hp _ mem_cons_self)).elim
        simp [block, replicate_succ, destutter_cons', skipCopies,
          contractTail (fun q h => hp q (mem_cons_of_mem _ h))]
    _ = _ := congrArg (destutter (· ≠ ·)) hw

/-- **Contracting runs commutes with reversal.** Over any alphabet with decidable equality,
contracting a finite word replaces each maximal block of identical letters by one letter.
Reversing before contraction or after it gives the same word, also for the empty word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16(c), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
whether contraction commutes with reversal. The identity is proved here. -/
theorem destutter_ne_reverse [DecidableEq α] (w : List α) :
    w.reverse.destutter (· ≠ ·) = (w.destutter (· ≠ ·)).reverse := by
  rw [← runCode_letters, runCode_reverse, map_reverse, runCode_letters]

/-- **Letter doubling leaves run contraction unchanged.** For a finite word over an alphabet
with decidable equality, replace every letter $a$ by the two-letter word $aa$, preserving input
order. Contracting adjacent equal letters in the result gives the contraction of the input.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16(b), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks to
prove invariance under doubling each letter. The proof is supplied here. -/
theorem destutter_ne_double_letters [DecidableEq α] (w : List α) :
    (w.flatMap fun a => [a, a]).destutter (· ≠ ·) = w.destutter (· ≠ ·) := by
  have aux (s : List α) (a : α) :
      (s.flatMap fun b => [b, b]).destutter' (· ≠ ·) a = s.destutter' (· ≠ ·) a := by
    induction s generalizing a with
    | nil => rfl
    | cons b s ih =>
      by_cases h : a = b
      · subst a; simp [ih]
      · simp [h, ih]
  cases w with
  | nil => rfl
  | cons a w => simp [destutter_cons', aux]

/-- **Palindrome criterion from run letters and lengths.** A finite word over an alphabet with
decidable equality equals its reversal exactly when two lists are palindromes: its contracted
word (one symbol per maximal run) and its run lengths in order. If these lists are $s$ and $m$,
the test is $s=s^R$ and $m=m^R$, including when both are empty.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 1, Exercise 16(d), p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
the equivalence using only the contracted letters. That converse is false for unequal mirrored run
lengths. The criterion using both projected sequences is proved here. -/
theorem palindrome_iff_run_letters_lengths [DecidableEq α] (w : List α) :
    w.Palindrome ↔ (w.destutter (· ≠ ·)).Palindrome ∧ (w.runCode.map Prod.snd).Palindrome := by
  simp only [Palindrome.iff_reverse_eq, ← runCode_letters, ← map_reverse, ← runCode_reverse]
  constructor
  · intro h; simp [h]
  · rintro ⟨hf, hs⟩
    have codes : w.reverse.runCode = w.runCode :=
      (zip_of_prod hf hs).trans (zip_of_prod (l := w.runCode.map Prod.fst)
        (l' := w.runCode.map Prod.snd) rfl rfl).symm
    exact (specs w.reverse).2.2.symm.trans ((congrArg (flatMap block) codes).trans (specs w).2.2)

end List
