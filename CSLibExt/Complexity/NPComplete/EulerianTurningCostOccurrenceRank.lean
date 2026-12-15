/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPreparedNameCount

/-!
# Computing the local rank of an occurrence from the raw prefix

The graph orders a variable's occurrences by filtering the full corner list. Its local index is
therefore the number of matching variable words strictly before the current corner. The earlier
framing and compactification preserve this order, so the runtime can count in raw words.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL Computability
open Cslib.Complexity.PolynomialEncoding.StackWords

private theorem idxOf_filter_eq_prefix {α : Type*} [BEq α] [LawfulBEq α] (xs : List α)
    (p : α → Bool) (x : α) (hx : x ∈ xs) (hp : p x = true) :
    (xs.filter p).idxOf x = ((xs.take (xs.idxOf x)).filter p).length := by
  induction xs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      rw [List.filter_cons_of_pos hp, List.idxOf_cons_self, List.idxOf_cons_self]
      rfl
    · have ht := ih (List.mem_of_ne_of_mem (Ne.symm h) hx)
      by_cases hy : p y = true
      · rw [List.filter_cons_of_pos hy, List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ h,
          List.take_succ_cons, List.filter_cons_of_pos hy, List.length_cons, ht]
      · rw [List.filter_cons_of_neg hy, List.idxOf_cons_ne _ h, List.take_succ_cons,
          List.filter_cons_of_neg hy, ht]

/-- Count the preceding corners of the same variable without any other reordering. -/
theorem TriangleFormula.occurrenceIndex_eq_prefix {n : ℕ} (φ : TriangleFormula n) (q : φ.Corner) :
    (φ.occurrenceIndex q).val =
      ((φ.corners.take (φ.corners.idxOf q)).filter
        fun u => decide ((φ.literalAt u).1 = (φ.literalAt q).1)).length := by
  have hq : q ∈ φ.corners := by rcases q with ⟨i, j⟩; simp [corners]
  exact idxOf_filter_eq_prefix φ.corners
    (fun u => decide ((φ.literalAt u).1 = (φ.literalAt q).1)) q hq (by simp)

/-- Counting the raw name in the prefix gives the ordinal of this literal within its variable's
ring, even when other names have large numerical values. -/
theorem preparedOccurrenceIndex_eq_raw_prefix (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (q : (prepareTriangles φ hw).Corner) (a : ℕ) (ha : a ∈ occurringVars (prepareFormula φ))
    (heq : ((prepareTriangles φ hw).literalAt q).1.val =
      (occurringVars (prepareFormula φ)).idxOf a) :
    ((prepareTriangles φ hw).occurrenceIndex q).val =
      numWordMatches (encodeNat a) ((occurrenceWords (prepareFormula φ)).take
        ((prepareTriangles φ hw).corners.idxOf q)) := by
  let T := prepareTriangles φ hw
  let N := (occurringVars (prepareFormula φ)).idxOf a
  let j := T.corners.idxOf q
  let f (l : ℕ × Bool) := decide (l.1 = N)
  have h := compactNamePrefixCount_eq (prepareFormula φ) a ha j
  rw [← prepareTriangles_cornerData φ hw] at h
  change (((T.corners.map T.cornerData).take j).filter f).length = _ at h
  rw [← List.map_take, List.filter_map, List.length_map] at h
  have hp : (fun u : T.Corner => decide ((T.literalAt u).1 = (T.literalAt q).1)) =
      f ∘ T.cornerData := by
    funext u
    change decide ((T.literalAt u).1 = (T.literalAt q).1) = decide ((T.literalAt u).1.val = N)
    change (T.literalAt q).1.val = N at heq
    rw [← heq]
    by_cases h : (T.literalAt u).1 = (T.literalAt q).1
    · simp [h]
    · have h' : (T.literalAt u).1.val ≠ (T.literalAt q).1.val := fun e => h (Fin.ext e)
      simp [h, h']
  change (T.occurrenceIndex q).val = _
  rw [T.occurrenceIndex_eq_prefix, hp]
  exact h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
