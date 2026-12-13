/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingLeavesAndCore
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-! # Joint census of leaves and cyclic vertices in all five-label mappings -/

open Finset Function MathlibExt.Probability.RandomMappingLeavesAndCore
namespace MathlibExtTest.RandomMappingLeavesAndCore

private abbrev V := Fin 5

-- Every cycle has length at most five. Test positive return times, including loops.
private def cyclic (f : V → V) := univ.filter (fun x ↦
  ((List.range 5).any (fun i ↦ decide (f^[i + 1] x = x))))

private def missingLabels (f : V → V) := univ.filter (fun x ↦ ∀ y, f y ≠ x)

private theorem census_core (f : V → V) : cyclic f = core f := by
  classical
  ext x
  simp only [cyclic, mem_filter, mem_univ, true_and, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, mem_core]
  constructor
  · rintro ⟨i, _, h⟩
    exact mk_mem_periodicPts (Nat.succ_pos i) h
  · intro h
    have pos := minimalPeriod_pos_of_mem_periodicPts h
    have size : minimalPeriod f x ≤ 5 := by simpa [V] using minimalPeriod_le_card (f := f) (x := x)
    refine ⟨minimalPeriod f x - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel pos]; exact isPeriodicPt_minimalPeriod f x

private theorem census_leaves (f : V → V) : missingLabels f = leaves f := by
  ext x; simp [missingLabels, leaves]

-- Each digit counts one joint event. The base exceeds the total number of maps,
-- so no carries can move observations between cells. The final five digits record
-- which core sizes occur when the prescribed labels 0 and 1 are both leaves.
private def tally (f : V → V) :=
  let c := (cyclic f).card - 1
  let s := missingLabels f
  4096 ^ (5 * c + s.card) + (if 0 ∈ s ∧ 1 ∈ s then 4096 ^ (25 + c) else 0)

private def pack (xs : List ℕ) := xs.foldr (fun x y ↦ x + 4096 * y) 0

example : (∑ f : V → V, tally f) = pack [0, 120, 360, 140, 5,
    0, 240, 600, 160, 0, 0, 360, 540, 0, 0, 0, 480, 0, 0, 0, 120, 0, 0, 0, 0,
    81, 108, 54, 0, 0] := by decide +kernel

-- Check the public laws separately from the enumeration: two prescribed labels
-- miss both draws for a core of size two; that core has 1,000 of the 3,125 maps.
example : leafLaw ({3, 4} : Finset V) (fun S ↦ {0, 1} ⊆ S) = 9 / 25 := by
  rw [inclusion_law _ _ (by decide) (by decide), ite_eq_left (by decide)]
  norm_num [Finset.card_insert_of_notMem]

example : probability (fun f : V → V ↦ (core f).card = 2) = 8 / 25 := by
  rw [core_size (by decide) (by decide)]; norm_num [Nat.descFactorial]

-- With one noncore label the representation has zero draws: this label is certainly
-- a leaf. Requiring even one cyclic label to be a leaf has probability zero.
example : leafLaw ({0, 1, 2, 3} : Finset V) (fun S ↦ {4} ⊆ S) = 1 ∧
    leafLaw ({0, 1, 2, 3} : Finset V) (fun S ↦ {0, 4} ⊆ S) = 0 := by
  constructor
  · rw [inclusion_law _ _ (by decide) (by decide), ite_eq_left (by decide)]
    norm_num [Finset.card_insert_of_notMem]
  · rw [inclusion_law _ _ (by decide) (by decide), ite_eq_right (by decide)]

end MathlibExtTest.RandomMappingLeavesAndCore
