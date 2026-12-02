/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.AMSJoinSize
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for single-key bag join sizes -/

namespace Cslib.Databases.AMSJoinSizeTests

open BagRelation

private abbrev Attr := Fin 3
private abbrev L : Finset Attr := {0, 1}
private abbrev R : Finset Attr := {0, 2}

private theorem leftHasKey : (0 : Attr) ∈ L := by decide
private theorem rightHasKey : (0 : Attr) ∈ R := by decide
private theorem onlyKeyShared : L ∩ R = {0} := by decide

private def leftTuple (k x : ℕ) : Tuple.Over ℕ L :=
  ⟨![some k, some x, none], by
    intro a
    fin_cases a <;> (first | change true = true ↔ _ | change false = true ↔ _) <;> decide⟩

private def rightTuple (k x : ℕ) : Tuple.Over ℕ R :=
  ⟨![some k, none, some x], by
    intro a
    fin_cases a <;> (first | change true = true ↔ _ | change false = true ↔ _) <;> decide⟩

private noncomputable def leftBag : BagRelation ℕ L :=
  Finsupp.single (leftTuple 0 10) 1 + Finsupp.single (leftTuple 0 20) 1 +
    Finsupp.single (leftTuple 1 10) 1

private noncomputable def rightBag : BagRelation ℕ R :=
  Finsupp.single (rightTuple 0 30) 3 + Finsupp.single (rightTuple 2 30) 4

private theorem leftHistogram :
    keyCounts leftHasKey leftBag = Finsupp.single 0 2 + Finsupp.single 1 1 := by
  simp only [keyCounts, BagRelation.project, leftBag, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single]
  change Finsupp.single 0 1 + Finsupp.single 0 1 + Finsupp.single 1 1 = _
  rw [← Finsupp.single_add]

private theorem rightHistogram :
    keyCounts rightHasKey rightBag = Finsupp.single 0 3 + Finsupp.single 2 4 := by
  simp only [keyCounts, BagRelation.project, rightBag, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single]
  rfl

private theorem sum_leftHistogram_mul (g : ℕ →₀ ℕ) :
    (keyCounts leftHasKey leftBag).sum (fun k m => m * g k) = 2 * g 0 + g 1 := by
  rw [leftHistogram, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [Finsupp.sum_single_index]

-- The two left tuples at key 0 each match a right tuple of multiplicity three.
-- The rows at keys 1 and 2 do not match.
example : totalMultiplicity (BagRelation.join leftBag rightBag) = 6 := by
  rw [totalMultiplicity_join_eq_sum_keyCounts leftHasKey rightHasKey onlyKeyShared]
  change (keyCounts leftHasKey leftBag).sum (fun k m => m * keyCounts rightHasKey rightBag k) = 6
  rw [sum_leftHistogram_mul, rightHistogram]
  simp

private def swapPayload : Equiv.Perm Attr := Equiv.swap 1 2

-- Renaming 1 to 2 makes the two left tuples at key 0 match each other, not just themselves.
example : totalMultiplicity (BagRelation.join leftBag (BagRelation.rename swapPayload leftBag)) =
    5 := by
  rw [totalMultiplicity_selfJoin_eq_sum_keyCounts_sq leftHasKey _ (by decide) (by decide)]
  simp only [pow_two]
  change (keyCounts leftHasKey leftBag).sum (fun k m => m * keyCounts leftHasKey leftBag k) = 5
  rw [sum_leftHistogram_mul, leftHistogram]
  simp

example : totalMultiplicity (BagRelation.join (0 : BagRelation ℕ L) rightBag) = 0 := by
  rw [totalMultiplicity_join_eq_sum_keyCounts leftHasKey rightHasKey onlyKeyShared]
  simp [keyCounts, BagRelation.project]

-- One fixed sign draw: the two rows at key 0 add and the row at key 1 subtracts.
example : amsSketch (keyCounts leftHasKey leftBag)
    (fun k (_ : Unit) => if k = 1 then -1 else 1) () = 1 := by
  rw [amsSketch, leftHistogram, Finsupp.sum_add_index']
  · norm_num [Finsupp.sum_single_index]
  · intro k
    simp
  · intro k m n
    rw [Nat.cast_add, add_mul]

end Cslib.Databases.AMSJoinSizeTests
