/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedKDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphPartitioning
  (GraphPartitioningInstance GraphPartitioningFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (K : ℕ) (i : FixedBoundInstance) :
    graphPartitioningUnitWeightsDec K (bitEncode i) = true ↔ WellFormed K i ∧
        GraphPartitioningFeasible (withBound i K) := by
  simp [graphPartitioningUnitWeightsDec, bitDecode_bitEncode]

/-- The block bound is inserted before the cut bound. -/
example : withBound ((2, [1, 1], [(0, 1, 1)], 1) : FixedBoundInstance) 2 = (2, [1, 1], [(0, 1,
    1)], 2, 1) := rfl

/-- One unit edge between two unit vertices, with cut bound `1`. -/
private abbrev edge : FixedBoundInstance := (2, [1, 1], [(0, 1, 1)], 1)

/-- With block bound `2` the edge stays inside one block: the decision problem accepts. -/
example : graphPartitioningUnitWeightsDec 2 (bitEncode edge) = true := by
  have hw : WellFormed 2 edge := by unfold WellFormed GraphPartitioning.WellFormed; decide
  have hf : GraphPartitioningFeasible (withBound edge 2) := by
    refine ⟨fun _ => 0, fun b => ?_, by simp⟩
    rw [Finset.sum_filter]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    split_ifs <;> subst_vars <;> simp_all
  simp [graphPartitioningUnitWeightsDec, bitDecode_bitEncode, hw, hf]

/-- The unit triangle with cut bound `2`. -/
private abbrev triangle : FixedBoundInstance := (3, [1, 1, 1], [(0, 1, 1), (1, 2, 1), (0, 2, 1)], 2)

/-- With block bound `1` every vertex needs its own block, which cuts all three unit edges, more
than `2`: the decision problem rejects. -/
example : WellFormed 1 triangle ∧
    graphPartitioningUnitWeightsDec 1 (bitEncode triangle) = false := by
  have hf : ¬ GraphPartitioningFeasible (withBound triangle 1) := by
    rintro ⟨c, hK, hJ⟩
    have h01 : c 0 ≠ c 1 := fun e => by
      have := hK (c 0)
      rw [Finset.sum_filter] at this
      simp [Finset.sum_range_succ, e] at this
      split_ifs at this <;> omega
    have h12 : c 1 ≠ c 2 := fun e => by
      have := hK (c 1)
      rw [Finset.sum_filter] at this
      simp [Finset.sum_range_succ, e] at this
    have h02 : c 0 ≠ c 2 := fun e => by
      have := hK (c 0)
      rw [Finset.sum_filter] at this
      simp [Finset.sum_range_succ, e] at this
    simp [h01, h12, h02] at hJ
  exact ⟨by unfold WellFormed GraphPartitioning.WellFormed; decide,
    by simp [graphPartitioningUnitWeightsDec, bitDecode_bitEncode, hf]⟩

/-- A vertex of weight `2` fits the block bound `2`, but weights must be `1`. -/
example : GraphPartitioningFeasible (withBound ((1, [2], [], 1) : FixedBoundInstance) 2) ∧
    ¬ WellFormed 2 ((1, [2], [], 1) : FixedBoundInstance) := by
  refine ⟨⟨fun _ => 0, fun b => ?_, by simp⟩, fun h => absurd h.2.1 (by decide)⟩
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> subst_vars <;> simp_all

/-- An edge of length `2` inside one block costs nothing, but lengths must be `1`. -/
example : GraphPartitioningFeasible (withBound ((2, [1, 1], [(0, 1, 2)],
    1) : FixedBoundInstance) 2) ∧
    ¬ WellFormed 2 ((2, [1, 1], [(0, 1, 2)], 1) : FixedBoundInstance) := by
  refine ⟨⟨fun _ => 0, fun b => ?_, by simp⟩, fun h => absurd h.2.2 (by decide)⟩
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> subst_vars <;> simp_all

/-- The block bound `0` is malformed for GRAPH PARTITIONING. -/
example : ¬ WellFormed 0 edge :=
    fun h => absurd h.1 (by unfold GraphPartitioning.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphPartitioningUnitWeightsDec 2 [true] = false := by
  have h : bitDecode (α := FixedBoundInstance) [true] = none := rfl
  simp [graphPartitioningUnitWeightsDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK
