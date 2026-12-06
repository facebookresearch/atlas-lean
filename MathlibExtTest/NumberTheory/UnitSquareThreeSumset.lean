/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.UnitSquareThreeSumset

open MetaMathlibExt
open scoped Pointwise

-- At the smallest allowed prime, compute the nonzero squares and all three-term sums directly.
example : ((Finset.univ.erase (0 : ZMod 7)).image (· ^ 2)) = {1, 2, 4} := by
  decide

example :
    let S := (Finset.univ.erase (0 : ZMod 7)).image (· ^ 2)
    S + S.image (· * 2) + S.image (· * 3) = Finset.univ := by
  decide

-- The square of 8 reduces to 1 modulo 7 but adjusts the sum from 6 to 20 modulo 49.
example : IsUnit (8 : ZMod 49) ∧ (8 : ZMod 7) = 1 ∧
    (8 : ZMod 49) ^ 2 * 1 + 1 ^ 2 * 2 + 1 ^ 2 * 3 = 20 := by
  exact ⟨(ZMod.isUnit_iff_coprime 8 49).mpr (by decide), by decide, by decide⟩

-- Modulo 1 the unit square 1 represents the only residue even though it is also zero.
example (x : Fin 3 → ZMod 1) (z : ZMod 1) :
    IsUnit (1 : ZMod 1) ∧ (∑ i, (1 : ZMod 1) ^ 2 * x i) = z :=
  ⟨isUnit_one, Subsingleton.elim _ _⟩

example (z : ZMod (7 ^ 2)) :
    ∃ a : Fin 3 → ZMod (7 ^ 2), (∀ i, ∃ u : ZMod (7 ^ 2), IsUnit u ∧ u ^ 2 = a i) ∧
      ∑ i, a i * ![1, 2, 3] i = z := by
  refine unit_square_three_sumset_eq_univ 7 2 (by decide) (by decide) ![1, 2, 3] ?_ z
  intro i
  fin_cases i
  · exact isUnit_one
  · exact (ZMod.isUnit_iff_coprime 2 (7 ^ 2)).mpr (by decide)
  · exact (ZMod.isUnit_iff_coprime 3 (7 ^ 2)).mpr (by decide)

-- Compute the complementary class among the units at the smallest allowed prime.
example :
    let U := Finset.univ.erase (0 : ZMod 7)
    U \ U.image (· ^ 2) = {3, 5, 6} := by
  decide

-- With classes (square, nonsquare, square) and coefficients (1, 2, 3), enumerate the sums.
example :
    let U := Finset.univ.erase (0 : ZMod 7)
    let S := U.image (· ^ 2)
    let N := U \ S
    S + N.image (· * 2) + S.image (· * 3) = {0, 1, 2, 3, 4, 5, 6} := by
  decide

-- The nonsquare class is empty at exponent zero: every residue is the square of the unit 1.
example (a : ZMod 1) : ∃ u : ZMod 1, IsUnit u ∧ u ^ 2 = a :=
  ⟨1, isUnit_one, Subsingleton.elim _ _⟩

example (z : ZMod (7 ^ 1)) :
    ∃ a : Fin 3 → ZMod (7 ^ 1),
      (∀ i, IsUnit (a i) ∧
        ((∃ u : ZMod (7 ^ 1), IsUnit u ∧ u ^ 2 = a i) ↔ (![true, false, true] : Fin 3 → Bool) i =
          true)) ∧
      ∑ i, a i * ![1, 2, 3] i = z := by
  refine unit_square_class_three_sumset_eq_univ 7 1 (by decide) (by decide) (by decide)
    ![1, 2, 3] ?_ ![true, false, true] z
  intro i
  fin_cases i
  · exact isUnit_one
  · exact (ZMod.isUnit_iff_coprime 2 (7 ^ 1)).mpr (by decide)
  · exact (ZMod.isUnit_iff_coprime 3 (7 ^ 1)).mpr (by decide)

-- The unit terms 1, 2, 4 have sum zero modulo 7, with each weight the square of the unit 1.
example :
    (∀ i : Fin 3, IsUnit ((![1, 2, 4] : Fin 3 → ZMod 7) i)) ∧
      (∀ i : Fin 3, ∃ u : ZMod 7, IsUnit u ∧ u ^ 2 = (![1, 1, 1] : Fin 3 → ZMod 7) i) ∧
      (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ZMod 7) i * ![1, 2, 4] i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isUnit_one
    · exact (ZMod.isUnit_iff_coprime 2 7).mpr (by decide)
    · exact (ZMod.isUnit_iff_coprime 4 7).mpr (by decide)
  · intro i
    refine ⟨1, isUnit_one, ?_⟩
    fin_cases i <;> decide
  · decide

-- Include a fourth, nonunit term to exercise the extension away from the three chosen indices.
open Classical in
example :
    ∃ a : Fin 4 → ZMod (7 ^ 1), (∀ i, ∃ u : ZMod (7 ^ 1), IsUnit u ∧ u ^ 2 = a i) ∧
      ∑ i, a i * ![1, 2, 4, 0] i = 0 := by
  refine unit_square_weighted_zero_sum_prime_power 7 1 4 (by decide) (by decide) ![1, 2, 4, 0] ?_
  refine (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i
  · exact isUnit_one
  · exact (ZMod.isUnit_iff_coprime 2 (7 ^ 1)).mpr (by decide)
  · exact (ZMod.isUnit_iff_coprime 4 (7 ^ 1)).mpr (by decide)
  · exact (by decide : ¬ (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) |>.elim hi

-- Enumerate the roots independently by testing coprimality of their representatives.
private def unitSquaresFinset (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  (Finset.univ.filter fun a : ZMod n => a.val.Coprime n).image (· ^ 2)

private lemma coe_unitSquaresFinset (n : ℕ) [NeZero n] :
    (unitSquaresFinset n : Set (ZMod n)) = unitSquareSet n := by
  ext x
  rw [mem_unitSquareSet_iff]
  simp only [unitSquaresFinset, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, eq_comm (b := x)]
  exact exists_congr fun a => by rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

-- The unit squares modulo 9 are 1, 4, 7; with all three coefficients 1, attaining 0 modulo 3
-- requires all three summands.
example : unitSquareSet 9 = ({1, 4, 7} : Set (ZMod 9)) := by
  rw [← coe_unitSquaresFinset, show unitSquaresFinset 9 = {1, 4, 7} by decide]
  simp only [Finset.coe_insert, Finset.coe_singleton]

example :
    unitSquareSet 9 * {1} + ((unitSquareSet 9 * {1} ∪ {0}) + (unitSquareSet 9 * {1} ∪ {0})) =
      Set.univ := by
  rw [← coe_unitSquaresFinset]
  let A := unitSquaresFinset 9 * {1}
  have h : A + ((A ∪ {0}) + (A ∪ {0})) = Finset.univ := by decide +revert
  simpa only [A, Finset.coe_add, Finset.coe_mul, Finset.coe_union, Finset.coe_singleton,
    Finset.coe_univ] using congrArg (fun s : Finset (ZMod 9) => (s : Set (ZMod 9))) h

-- This time the optional cosets are distinct from the mandatory one modulo 5.
example :
    unitSquareSet 5 * {1} + ((unitSquareSet 5 * {2} ∪ {0}) + (unitSquareSet 5 * {3} ∪ {0})) =
      Set.univ := by
  rw [← coe_unitSquaresFinset]
  let A := unitSquaresFinset 5
  have h : A * {1} + ((A * {2} ∪ {0}) + (A * {3} ∪ {0})) = Finset.univ := by decide +revert
  simpa only [A, Finset.coe_add, Finset.coe_mul, Finset.coe_union, Finset.coe_singleton,
    Finset.coe_univ] using congrArg (fun s : Finset (ZMod 5) => (s : Set (ZMod 5))) h

-- Client: the first two summands need not come from the same coset modulo 9.
example :
    unitSquareSet (3 ^ 2) * {1} +
      ((unitSquareSet (3 ^ 2) * {2} ∪ {0}) + (unitSquareSet (3 ^ 2) * {4} ∪ {0})) =
        Set.univ :=
  three_unitSquare_cosets_cover 3 2 (by decide) (by decide) (by decide) 1 2 4 isUnit_one
    ((ZMod.isUnit_iff_coprime 2 (3 ^ 2)).mpr (by decide))
    ((ZMod.isUnit_iff_coprime 4 (3 ^ 2)).mpr (by decide))
