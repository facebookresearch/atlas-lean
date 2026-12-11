/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Ambiguity from interval bursts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan compares ordinary Hamming
balls to minimum distance. Here errors are charged by interval length rather than the number of
substitutions.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IntervalBurstConfusion
open Finset
variable {A M : Type*}

/-- **Allowed burst positions.** A nonwrapping burst of integer length $b$ starting at
position $a$ can affect the half-open interval from $a$ through $a+b-1$. A zero-length
burst affects no position. Coordinates of a finite word outside the interval stay unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source counts individual
Hamming disagreements. The nonwrapping burst model is defined here. -/
def Window (a b i : ℕ) := a ≤ i ∧ i < a+b

/-- **Compatibility with one burst.** A received word over any alphabet agrees with its
parent outside one window of the given length. Multiple substitutions inside it are allowed;
no cyclic wrap is used. The predicate can also be applied to words indexed by all naturals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book's ordinary error balls
bound Hamming count. This compatibility predicate charges burst span. -/
def Reach (x y : ℕ → A) (b : ℕ) := ∃ a, ∀ i, ¬Window a b i → x i=y i

/-- **Common observations are exactly two-window covers.** Two words with a finite known
disagreement set can produce a common received word under respective burst budgets $s,t$
exactly when the disagreement set is covered by an $s$-window and a $t$-window. The reverse
implication constructs the witness by taking the second parent's symbols inside the first
window and the first parent's symbols elsewhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 compares ordinary
balls of two parents. The exact witness for one interval per parent is derived here. -/
theorem overlap (x y : ℕ → A) (D : Finset ℕ) (hd : ∀ i, i ∈ D ↔ x i ≠ y i) (s t : ℕ) :
    (∃ r, Reach x r s ∧ Reach y r t) ↔ ∃ a b, ∀ i ∈ D, Window a s i ∨ Window b t i := by
  classical
  constructor
  · rintro ⟨r,⟨a,ha⟩,b,hb⟩; refine ⟨a,b,?_⟩; intro i hi; by_contra! n
    exact ((hd i).mp hi) ((ha i n.1).trans (hb i n.2).symm)
  · rintro ⟨a,b,h⟩; let r := fun i ↦ if Window a s i then y i else x i
    refine ⟨r,⟨a,fun i hi ↦ by simp [r,hi]⟩,b,?_⟩; intro i hi
    by_cases n : Window a s i
    · simp [r,n]
    · have e : x i=y i := by by_contra ne; exact (h i ((hd i).mpr ne)).elim n hi
      simp [r,n,e]

/-- **Greedy removal of one interval.** Cover a finite set of positions from its least
remaining site with a burst of length $b$, then return just the uncovered sites. If the set
is already empty, the remainder is empty as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source's Hamming decoder does
not order the disagreement sites. This burst-cover operation is local. -/
def rest (D : Finset ℕ) (b : ℕ) := if h : D.Nonempty then D.filter (fun i ↦ D.min' h+b ≤ i) else ∅

private lemma subsetAfter (D : Finset ℕ) (h : D.Nonempty) (b a : ℕ)
    (first : Window a b (D.min' h)) :
    ∀ i ∈ rest D b, i ∈ D ∧ ¬Window a b i := by
  intro i hi; simp only [rest,dite_eq_left h,mem_filter] at hi
  exact ⟨hi.1,by unfold Window at *; omega⟩

private lemma one (D : Finset ℕ) (t : ℕ) : rest D t = ∅ ↔ ∃ a, ∀ i ∈ D, Window a t i := by
  by_cases n : D.Nonempty
  · constructor
    · intro z; refine ⟨D.min' n,fun i hi ↦ ⟨min'_le _ _ hi,?_⟩⟩; by_contra! bad
      have q : i ∈ rest D t := by simp [rest,n,hi,bad]
      rw [z] at q; exact (notMem_empty i q)
    · rintro ⟨a,ok⟩; apply eq_empty_iff_forall_notMem.mpr; intro i hi
      obtain ⟨hd,miss⟩ := subsetAfter _ n t a (ok _ (min'_mem ..)) i hi; exact miss (ok i hd)
  · simp [not_nonempty_iff_eq_empty.mp n,rest]

/-- **Two possible orders suffice.** To decide whether finitely many disagreement positions
fit within two bursts of prescribed, possibly unequal lengths, greedily remove the leftmost
window then do so once more. Try both orders of the two budgets. One order succeeds exactly
when a cover exists, even with empty disagreements, gaps, or a zero budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. This constructive burst test
strengthens the local two-window criterion; it is not part of the source's ordinary
minimum-distance bound. -/
theorem greedy (D : Finset ℕ) (s t : ℕ) :
    (∃ a b, ∀ i ∈ D, Window a s i ∨ Window b t i) ↔
      rest (rest D s) t = ∅ ∨ rest (rest D t) s = ∅ := by
  by_cases n : D.Nonempty
  · have build (u v : ℕ) (z : rest (rest D u) v = ∅) :
        ∃ a b, ∀ i ∈ D, Window a u i ∨ Window b v i := by
      obtain ⟨b,h⟩ := (one _ _).mp z; refine ⟨D.min' n,b,?_⟩; intro i hi
      by_cases far : D.min' n+u ≤ i
      · exact Or.inr (h i (by simp [rest,n,hi,far]))
      · exact Or.inl ⟨min'_le D i hi,by omega⟩
    constructor
    · rintro ⟨a,b,cover⟩; rcases cover _ (min'_mem D n) with x|x
      · left; apply (one _ _).mpr; refine ⟨b,?_⟩; intro i hi
        obtain ⟨hd,no⟩ := subsetAfter _ n _ _ x i hi
        exact (cover i hd).resolve_left no
      · right; apply (one _ _).mpr; refine ⟨a,?_⟩; intro i hi
        obtain ⟨hd,no⟩ := subsetAfter _ n _ _ x i hi
        exact (cover i hd).resolve_right no
    · rintro (z|z)
      · exact build _ _ z
      · obtain ⟨b,a,h⟩ := build _ _ z; exact ⟨a,b,fun i hi ↦ (h i hi).symm⟩
  · simp [not_nonempty_iff_eq_empty.mp n,rest]

end MathlibExt.InformationTheory.IntervalBurstConfusion
