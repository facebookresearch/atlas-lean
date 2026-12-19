/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Equal observations after a single deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan considers substitutions at
known positions via Hamming disagreement. The shortening channel, run fibers and ambiguity counts
here concern deletions instead.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleDeletionRunFibers
open Finset
variable {A : Type*} {n : ℕ}

/-- **Delete one position.** For a word of length $n+1$, omit the chosen position and
shift the remaining suffix one step to the left. The shortened word carries no deletion
marker, so different positions can have the same output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book counts mismatching
coordinates in equal-length words. The single-deletion observation map is local. -/
def trace (w : Fin (n + 1) → A) (i : Fin (n + 1)) (k : Fin n) := w (i.succAbove k)

/-- **Fibers are the constant-symbol runs.** For two ordered valid deletion positions in a
nonempty word over any alphabet, the two traces agree iff there is no adjacent symbol change
from the first position up to the second. Under uniform deletion this means a trace receives
one unit of probability $1/(n+1)$ from every position in its run, not one unit per distinct
trace. The criterion includes coincident positions and intervals at either boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source considers ordinary
symbol substitutions. This exact equality criterion for shortened words is derived here. -/
theorem same (w : Fin (n + 1) → A) (i j : Fin (n + 1)) (le : i ≤ j) :
    trace w i = trace w j ↔
      ∀ k : Fin n, i ≤ k.castSucc → k.castSucc < j → w k.castSucc = w k.succ := by
  constructor
  · intro eq k lo hi; have h := congrFun eq k
    simpa only [trace,Fin.succAbove_of_le_castSucc _ _ lo,Fin.succAbove_of_castSucc_lt _ _ hi]
      using h.symm
  · intro h; funext k; unfold trace
    by_cases low : k.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ low,Fin.succAbove_of_castSucc_lt _ _ (low.trans_le le)]
    · by_cases high : k.castSucc < j
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt low),
          Fin.succAbove_of_castSucc_lt _ _ high]
        exact (h k (le_of_not_gt low) high).symm
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt low),
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt high)]

/-- **Prefix trace inventory.** Collect the distinct shortened words obtained by deleting
one position at or before the specified position. This is a set of words, not a multiset;
repeated outcomes are represented once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Definition 5.3 motivates
distinguishability of received words. This prefix inventory for deletions is defined here. -/
def seen [DecidableEq A] (w : Fin (n + 1) → A) (j : Fin (n + 1)) :=
  (univ.filter (· ≤ j)).image (trace w)

/-- **Each transition creates exactly one new observation.** In a finite nonempty word with
decidable symbol equality, the number of distinct deletion observations obtainable through a
position is one plus the number of symbol changes strictly before it. In particular the last
position yields the size of the full single-deletion ball. Runs with the same symbol separated
by another run are counted separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book's Hamming balls do not
shorten a word. The exact deletion-ball cardinality for every prefix is proved here. -/
theorem cardinal [DecidableEq A] (w : Fin (n + 1) → A) (j : Fin (n + 1)) :
    (seen w j).card = 1 + #{k : Fin n | k.castSucc < j ∧ w k.castSucc ≠ w k.succ} := by
  induction j using Fin.induction with
  | zero =>
    have e : (univ.filter (· ≤ (0 : Fin (n + 1)))) = {0} := by ext; simp
    unfold seen; rw [e]; simp
  | succ k ih =>
    let U := seen w k.castSucc
    let D := univ.filter fun t : Fin n ↦ t.castSucc < k.castSucc ∧ w t.castSucc ≠ w t.succ
    have next : seen w k.succ = insert (trace w k.succ) U := by
      ext r; simp only [seen,U,mem_image,mem_filter,mem_univ,true_and,mem_insert]; constructor
      · rintro ⟨i,lo,rfl⟩; by_cases eq : i=k.succ
        · exact Or.inl (eq ▸ rfl)
        · have vi : i.val ≠ k.val+1 := fun e ↦ eq (Fin.ext e)
          exact Or.inr ⟨i,by change i.val ≤ k.val+1 at lo; change i.val ≤ k.val; omega,rfl⟩
      · rintro (rfl|⟨i,lo,rfl⟩)
        · exact ⟨k.succ,le_rfl,rfl⟩
        · exact ⟨i,lo.trans (Fin.castSucc_le_succ k),rfl⟩
    have prior : trace w k.succ ∈ U ↔ w k.castSucc = w k.succ := by
      constructor
      · intro h; obtain ⟨i,hi,e⟩ := mem_image.mp h; have lo := (mem_filter.mp hi).2
        exact (same w i k.succ (lo.trans (Fin.castSucc_le_succ k))).mp e k lo Fin.castSucc_lt_succ
      · intro eq; apply mem_image.mpr; refine ⟨k.castSucc,by simp,?_⟩
        apply (same w k.castSucc k.succ (Fin.castSucc_le_succ k)).mpr; intro t lo hi
        have et : t=k := by
          apply Fin.ext; change k.val ≤ t.val at lo; change t.val < k.val+1 at hi; omega
        simpa [et] using eq
    rw [next]; change U.card = 1+D.card at ih
    by_cases e : w k.castSucc=w k.succ
    · have eq : univ.filter (fun t : Fin n ↦ t.castSucc < k.succ ∧ w t.castSucc ≠ w t.succ) =
          D := by
        ext t; simp only [D,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.val_succ,Fin.val_castSucc]
        by_cases h : t=k
        · simp [h,e]
        · have ne : t.val ≠ k.val := fun z ↦ h (Fin.ext z)
          have cmp : (t.val < k.val+1) ↔ t.val < k.val := by omega
          rw [cmp]
      rw [insert_eq_of_mem (prior.mpr e),eq]; exact ih
    · have eq : univ.filter (fun t : Fin n ↦ t.castSucc < k.succ ∧ w t.castSucc ≠ w t.succ) =
          insert k D := by
        ext t; simp only [D,mem_filter,mem_univ,true_and,mem_insert,Fin.lt_def,Fin.val_succ,
          Fin.val_castSucc]
        by_cases h : t=k
        · simp [h,e]
        · have ne : t.val ≠ k.val := fun z ↦ h (Fin.ext z)
          have cmp : (t.val < k.val+1) ↔ t.val < k.val := by omega
          simp only [cmp,h,false_or]
      rw [card_insert_of_notMem (fun h ↦ e (prior.mp h)),eq,card_insert_of_notMem (by simp [D])]
      omega

end MathlibExt.InformationTheory.SingleDeletionRunFibers
