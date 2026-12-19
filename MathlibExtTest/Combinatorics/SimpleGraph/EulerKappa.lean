/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.EulerKappa

open SimpleGraph SimpleGraph.EulerKappa

-- Two copies of each edge of a triangle, with distinct edge names. The initial circular
-- word is 012012, so the interlacement graph is K₃. Turning at 0 reverses the first lap.
private def triangle : Ends (Fin 3) (Fin 6) := fun e b =>
  if b then Fin.ofNat 3 (e.val + 1) else Fin.ofNat 3 e.val
private def tour : List (Fin 6 × Bool) :=
  [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false)]
private def turned : List (Fin 6 × Bool) :=
  [(2, true), (1, true), (0, true), (3, false), (4, false), (5, false)]
private lemma triangle_four : FourValent triangle := (checkFour_spec _).mp (by decide +kernel)
private lemma valid : Euler triangle 0 tour := (checkEuler_spec ..).mp (by decide +kernel)
private lemma valid' : Euler triangle 0 turned := (checkEuler_spec ..).mp (by decide +kernel)

example : Proper triangle tour turned := (applyTurn_spec ..).mp ⟨0, 3, 0, by decide +kernel⟩
example : replay triangle tour [(0, 3, 0), (0, 3, 0)] = some tour ∧
    applyTurn triangle tour 0 2 0 = none ∧ applyTurn triangle tour 0 6 0 = none ∧
    applyTurn triangle tour 5 3 0 = none := by decide +kernel

private lemma before : interlace (word triangle tour) = ⊤ := by
  ext x y; change (x ≠ y ∧ Alternates (letters x y _)) ↔ x ≠ y
  unfold Alternates; revert x y; decide +kernel
private lemma after : interlace (word triangle turned) =
    (⊤ : SimpleGraph (Fin 3)).localComplement 0 := by
  rw [← before]; exact circuit_kappa triangle triangle_four (m := tour.take 3) (n := tour.drop 3)
    valid ((follows_spec ..).mp (by decide +kernel)) ((follows_spec ..).mp (by decide +kernel))
    (by decide) (by decide)
example : (interlace (word triangle turned)).Adj 0 1 ∧ (interlace (word triangle turned)).Adj 0 2 ∧
    ¬(interlace (word triangle turned)).Adj 1 2 := by rw [after]; simp [localComplement_adj]
example (X : Set (Fin 3)) : (interlace (word triangle tour)).cutRank X =
    (interlace (word triangle turned)).cutRank X := cutRank_eq triangle triangle_four valid' valid X

-- A bouquet of two loops has four incidences, not two. Reversing one length-one segment
-- changes its incidence direction but no edge names or interlacements. Reusing edge 0
-- in place of the other loop is rejected, despite still giving a closed walk.
private def bouquet : Ends Unit (Fin 2) := fun _ _ => ()
private def loops : List (Fin 2 × Bool) := [(0, false), (1, false)]
example : checkFour bouquet = true ∧ checkEuler bouquet () loops = true ∧
    applyTurn bouquet loops 1 1 () = some [(0, false), (1, true)] ∧
    checkEuler bouquet () [(0, false), (0, true)] = false := by decide +kernel

-- Bringing named edge 3 to the front in its original direction can require a preparatory
-- turn away from the base point. Here the first turn is at 1 and the second at 0.
private def aligned : List (Fin 6 × Bool) :=
  [(3, false), (0, true), (2, true), (1, true), (4, false), (5, false)]
example : replay triangle tour [(1, 3, 1), (0, 2, 0)] = some aligned ∧
    checkEuler triangle 0 aligned = true := by decide +kernel
example : Relation.ReflTransGen (Proper triangle) tour aligned :=
  (replay_spec ..).mp ⟨[(1, 3, 1), (0, 2, 0)], by decide +kernel⟩
