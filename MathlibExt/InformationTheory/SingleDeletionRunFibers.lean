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
# Equal words after a single deletion

Deleting one position of a word (`Fin.removeNth`): the criterion for two deletion positions
to give the same word, and the number of distinct words obtained by deleting one position at
or before a given position.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleDeletionRunFibers
open Finset
variable {A : Type*} {n : ℕ}

/-- **Fibers are the constant-symbol runs.** For two ordered valid deletion positions in a
nonempty word over any alphabet, deleting either position gives the same word iff there is no
adjacent symbol change from the first position up to the second. The criterion includes
coincident positions and intervals at either boundary.

Source: N. J. A. Sloane, *On single-deletion-correcting codes* (2002, arXiv:math/0207197),
§2, p. 6, restated at the start of §5, p. 14 (not read; unverified), which states the run count
of `cardinal` for binary words; this criterion is the reason behind it. -/
theorem same (w : Fin (n + 1) → A) (i j : Fin (n + 1)) (le : i ≤ j) :
    i.removeNth w = j.removeNth w ↔
      ∀ k : Fin n, i ≤ k.castSucc → k.castSucc < j → w k.castSucc = w k.succ := by
  constructor
  · intro eq k lo hi; have h := congrFun eq k
    simpa only [Fin.removeNth_apply,Fin.succAbove_of_le_castSucc _ _ lo,
      Fin.succAbove_of_castSucc_lt _ _ hi]
      using h.symm
  · intro h; funext k; simp only [Fin.removeNth_apply]
    by_cases low : k.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ low,Fin.succAbove_of_castSucc_lt _ _ (low.trans_le le)]
    · by_cases high : k.castSucc < j
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt low),
          Fin.succAbove_of_castSucc_lt _ _ high]
        exact (h k (le_of_not_gt low) high).symm
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt low),
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt high)]

/-- **Prefix deletion inventory.** Collect the distinct shortened words obtained by deleting
one position at or before the specified position. This is a set of words, not a multiset;
repeated outcomes are represented once. -/
def seen [DecidableEq A] (w : Fin (n + 1) → A) (j : Fin (n + 1)) :=
  (univ.filter (· ≤ j)).image fun i : Fin (n + 1) ↦
    (i.removeNth w : Fin n → A)

/-- **Each transition creates exactly one new observation.** In a finite nonempty word with
decidable symbol equality, the number of distinct deletion observations obtainable through a
position is one plus the number of symbol changes strictly before it. Runs with the same
symbol separated by another run are counted separately.

Source: N. J. A. Sloane, *On single-deletion-correcting codes* (2002, arXiv:math/0207197),
§2, p. 6, restated at the start of §5, p. 14 (not read; unverified): for a binary word,
the number of distinct words obtained by deleting one symbol is its number of runs. -/
theorem cardinal [DecidableEq A] (w : Fin (n + 1) → A) (j : Fin (n + 1)) :
    (seen w j).card = 1 + #{k : Fin n | k.castSucc < j ∧ w k.castSucc ≠ w k.succ} := by
  induction j using Fin.induction with
  | zero =>
    have e : (univ.filter (· ≤ (0 : Fin (n + 1)))) = {0} := by ext; simp
    unfold seen; rw [e]; simp
  | succ k ih =>
    let U := seen w k.castSucc
    let D := univ.filter fun t : Fin n ↦ t.castSucc < k.castSucc ∧ w t.castSucc ≠ w t.succ
    have next : seen w k.succ = insert (k.succ.removeNth w) U := by
      ext r; simp only [seen,U,mem_image,mem_filter,mem_univ,true_and,mem_insert]; constructor
      · rintro ⟨i,lo,rfl⟩; by_cases eq : i=k.succ
        · exact Or.inl (eq ▸ rfl)
        · have vi : i.val ≠ k.val+1 := fun e ↦ eq (Fin.ext e)
          exact Or.inr ⟨i,by change i.val ≤ k.val+1 at lo; change i.val ≤ k.val; omega,rfl⟩
      · rintro (rfl|⟨i,lo,rfl⟩)
        · exact ⟨k.succ,le_rfl,rfl⟩
        · exact ⟨i,lo.trans (Fin.castSucc_le_succ k),rfl⟩
    have prior : k.succ.removeNth w ∈ U ↔ w k.castSucc = w k.succ := by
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
