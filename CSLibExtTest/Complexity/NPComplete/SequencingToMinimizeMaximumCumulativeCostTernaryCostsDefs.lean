/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
  (SequencingToMinimizeMaximumCumulativeCostInstance Task cost
    SequencingToMinimizeMaximumCumulativeCostFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingToMinimizeMaximumCumulativeCostInstance) :
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (bitEncode i) = true ↔
      WellFormed i ∧ SequencingToMinimizeMaximumCumulativeCostFeasible i := by
  simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, bitDecode_bitEncode]

/-- Costs `+1` and `-1`, the given pairs, and the bound `0`. -/
private abbrev pm (ps : List (ℕ × ℕ)) : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(1, 0), (0, 1)], ps, (0, 0))

/-- Without pairs, with costs `+1` and `-1`. -/
private theorem pm_nil_wellFormed : WellFormed (pm []) := by
  have h : (∀ a, ¬ SequencingToMinimizeMaximumCumulativeCost.Prec (pm []) a a) ∧
      ∀ a b c, SequencingToMinimizeMaximumCumulativeCost.Prec (pm []) a b →
        SequencingToMinimizeMaximumCumulativeCost.Prec (pm []) b c →
          SequencingToMinimizeMaximumCumulativeCost.Prec (pm []) a c := by
    unfold SequencingToMinimizeMaximumCumulativeCost.Prec; decide
  exact ⟨⟨by decide, { irrefl := h.1, trans := h.2 }⟩, by unfold cost; decide⟩

/-- With the pair `(0, 1)`. -/
private theorem pm_cons_wellFormed : WellFormed (pm [(0, 1)]) := by
  have h : (∀ a, ¬ SequencingToMinimizeMaximumCumulativeCost.Prec (pm [(0, 1)]) a a) ∧
      ∀ a b c, SequencingToMinimizeMaximumCumulativeCost.Prec (pm [(0, 1)]) a b →
        SequencingToMinimizeMaximumCumulativeCost.Prec (pm [(0, 1)]) b c →
          SequencingToMinimizeMaximumCumulativeCost.Prec (pm [(0, 1)]) a c := by
    unfold SequencingToMinimizeMaximumCumulativeCost.Prec; decide
  exact ⟨⟨by decide, { irrefl := h.1, trans := h.2 }⟩, by unfold cost; decide⟩

/-- Running the `-1` task first keeps the cumulative costs at `-1` and `0`. -/
private theorem pm_nil_feasible : SequencingToMinimizeMaximumCumulativeCostFeasible (pm []) :=
  ⟨![1, 0], by decide, by unfold SequencingToMinimizeMaximumCumulativeCost.Prec; decide,
    by unfold cost SequencingToMinimizeMaximumCumulativeCost.bound; decide⟩

/-- If task `0` (cost `+1`) must come first, its prefix already costs `1 > 0`. -/
private theorem pm_cons_infeasible :
    ¬ SequencingToMinimizeMaximumCumulativeCostFeasible (pm [(0, 1)]) := by
  rintro ⟨σ, -, hp, hs⟩
  have h01 := hp 0 1 (by unfold SequencingToMinimizeMaximumCumulativeCost.Prec; decide)
  have hset : (Finset.univ.filter fun t' => σ t' ≤ σ 0) = {0} := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases t' <;> simp
    omega
  have h := hs 0
  rw [hset, Finset.sum_singleton] at h
  revert h
  unfold cost SequencingToMinimizeMaximumCumulativeCost.bound
  decide

/-- The decision problem accepts the encoding of `pm []`. -/
example :
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (bitEncode (pm [])) = true := by
  simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, bitDecode_bitEncode,
    pm_nil_wellFormed, pm_nil_feasible]

/-- It rejects the encoding of the well-formed instance `pm [(0, 1)]`. -/
example : WellFormed (pm [(0, 1)]) ∧
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (bitEncode (pm [(0, 1)])) = false :=
  ⟨pm_cons_wellFormed, by
    simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, bitDecode_bitEncode,
      pm_cons_infeasible]⟩

/-- Costs `+2` and `-2` with the bound `0`: a well-formed instance of the general problem, and
feasible, but a cost `2` is outside `{-1, 0, 1}`. -/
private abbrev pm2 : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(2, 0), (0, 2)], [], (0, 0))

/-- Malformed: `pm2` is rejected only because of its costs. -/
example : SequencingToMinimizeMaximumCumulativeCost.WellFormed pm2 ∧
    SequencingToMinimizeMaximumCumulativeCostFeasible pm2 ∧ ¬ WellFormed pm2 ∧
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (bitEncode pm2) = false := by
  have h : (∀ a, ¬ SequencingToMinimizeMaximumCumulativeCost.Prec pm2 a a) ∧
      ∀ a b c, SequencingToMinimizeMaximumCumulativeCost.Prec pm2 a b →
        SequencingToMinimizeMaximumCumulativeCost.Prec pm2 b c →
          SequencingToMinimizeMaximumCumulativeCost.Prec pm2 a c := by
    unfold SequencingToMinimizeMaximumCumulativeCost.Prec; decide
  have hw : ¬ WellFormed pm2 := fun h => absurd (h.2 0) (by unfold cost; decide)
  refine ⟨⟨by decide, { irrefl := h.1, trans := h.2 }⟩,
    ⟨![1, 0], by decide, by unfold SequencingToMinimizeMaximumCumulativeCost.Prec; decide,
      by unfold cost SequencingToMinimizeMaximumCumulativeCost.bound; decide⟩, hw, ?_⟩
  simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, bitDecode_bitEncode, hw]

/-- The cost `0` is allowed: the pair `(3, 3)` stands for `3 - 3`. -/
example :
    cost (([(3, 3)], [], (0, 0)) : SequencingToMinimizeMaximumCumulativeCostInstance) 0 = 0 := by
  unfold cost; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec [true] = false := by
  have h : bitDecode (α := SequencingToMinimizeMaximumCumulativeCostInstance) [true] = none := rfl
  simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts
