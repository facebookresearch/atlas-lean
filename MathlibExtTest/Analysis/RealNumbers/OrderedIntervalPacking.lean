/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.OrderedIntervalPacking
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-! # Disjoint intervals, saturated windows, and orders with no first element -/

open Set Real

namespace OrderedIntervalPackingTest

-- Lebl I v6.3, §1.4, Exercise 1.4.7, p. 43: S is a set of intervals, not an enumerated
-- family. Even if degenerate endpoint choices allow the empty interval, it occurs only once.
example (S : Set (Set ℝ)) (hI : ∀ J ∈ S, ∃ a b, J = Ioo a b) (hd : S.PairwiseDisjoint id) :
    S.Countable := by
  let T := {J ∈ S | J.Nonempty}
  have hT : T ⊆ S := fun _ h ↦ h.1
  have hc : T.Countable := (hd.subset hT).countable_of_isOpen (fun J h ↦ by
    obtain ⟨a, b, rfl⟩ := hI J h.1
    exact isOpen_Ioo) (fun _ h ↦ h.2)
  apply (hc.insert ∅).mono
  intro J hJ
  exact (eq_empty_or_nonempty J).elim (fun e ↦ Or.inl e) (fun h ↦ Or.inr ⟨hJ, h⟩)

-- At exact capacity there is one layout; with positive slack there is more than one;
-- with less than the total length none exists, even though each length fits by itself.
example : let w (n : ℕ) := (1 / 2 : ℝ) ^ n
          (∃! x, IsOrderedIntervalPacking w 2 x) ∧ (∃ x, IsOrderedIntervalPacking w 3 x) ∧
          ¬ (∃! x, IsOrderedIntervalPacking w 3 x) ∧ ¬ ∃ x, IsOrderedIntervalPacking w 1 x := by
  intro w
  have h : HasSum w 2 := by
    convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) using 1; norm_num
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have C := exists_and_existsUnique_orderedIntervalPacking hw h.summable
  rw [(C 2).2, (C 3).1, (C 3).2, (C 1).1, h.tsum_eq]; norm_num

-- A nonconstant slack is allowed, not just a common translation. The prefix lengths on a
-- two-point order are 0 and 1. The layout with left endpoints 0 and 2 leaves an interior gap.
example : IsOrderedIntervalPacking (fun _ : Bool ↦ (1 : ℝ)) 3 (fun i ↦ if i then 2 else 0) := by
  have hs := (hasSum_fintype (fun _ : Bool ↦ (1 : ℝ))).summable
  apply (orderedIntervalPacking_iff_monotone_slack (fun _ ↦ zero_le_one) hs 3).2
  have pref (i : Bool) : (∑' _ : Iio i, (1 : ℝ)) = if i then 1 else 0 := by
    have h := tsum_subtype (Iio i) (fun _ : Bool ↦ (1 : ℝ))
    change (∑' _ : Iio i, (1 : ℝ)) = _ at h
    rw [h]; cases i <;> norm_num [tsum_fintype, Fintype.sum_bool, indicator_apply, mem_Iio]
    decide
  constructor
  · intro i j hij; simp only [pref]; cases i <;> cases j <;> norm_num
    exact (show ¬ true ≤ false by decide) hij
  · intro i; simp only [pref]; cases i <;> norm_num [tsum_fintype, Fintype.sum_bool]

-- Each individual displacement is within the allowed slack, but placing the first interval
-- at 1 and the next at 1 would spend the spare unit twice. The intervals would coincide.
example : ¬ IsOrderedIntervalPacking (fun _ : Bool ↦ (1 : ℝ)) 3 (fun _ ↦ 1) := by
  intro H
  have h := H.2 false true (by decide)
  norm_num at h

-- A dense linear order with no endpoints still has strictly positive, uniquely packable lengths.
example : ∃ w : ℚ → ℝ, (∀ i, 0 < w i) ∧ ∃! x, IsOrderedIntervalPacking w 1 x :=
  countable_iff_exists_positive_lengths_unique_packing.mp inferInstance

-- The converse excludes the real line as an index set, not just finite-capacity violations.
example : ¬ ∃ w : ℝ → ℝ, (∀ i, 0 < w i) ∧ ∃! x, IsOrderedIntervalPacking w 1 x :=
  fun h ↦ not_countable (countable_iff_exists_positive_lengths_unique_packing.mpr h)

-- If zero widths are allowed, even the real order has uniquely packable lengths in the
-- unit window: put all the length at index zero and no length anywhere else.
example : ∃! x : ℝ → ℝ, IsOrderedIntervalPacking (fun i ↦ if i = 0 then 1 else 0) 1 x := by
  have h := hasSum_ite_eq (0 : ℝ) (1 : ℝ)
  exact ((exists_and_existsUnique_orderedIntervalPacking
    (fun i ↦ by split <;> norm_num) h.summable 1).2).mpr h.tsum_eq

end OrderedIntervalPackingTest
