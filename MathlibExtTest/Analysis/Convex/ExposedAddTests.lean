/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.ExposedAdd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Ties and nonattainment when maximizing on a pointwise sum -/

open scoped Pointwise

private def lineAtOne : Set (ℝ × ℝ) := {p | p.1 = 1}
private noncomputable def horizontal : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

private theorem tied (y : ℝ) : (1, y) ∈ horizontal.toExposed lineAtOne := by
  refine ⟨rfl, ?_⟩
  intro p hp
  change p.1 = 1 at hp
  change p.1 ≤ 1
  exact hp.le

-- A whole line ties in this direction, not just one selected maximizing point.
example (y z : ℝ) : (1, y) + (1, z) ∈ horizontal.toExposed (lineAtOne + lineAtOne) := by
  rw [horizontal.toExposed_add]
  exact Set.mem_add.mpr ⟨(1, y), tied y, (1, z), tied z, rfl⟩

-- Translating an open half-plane by a line does not create a maximizer.
example : horizontal.toExposed ({p : ℝ × ℝ | p.1 < 1} + lineAtOne) = ∅ := by
  have noMax : horizontal.toExposed {p : ℝ × ℝ | p.1 < 1} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ ⟨hx, hmax⟩
    obtain ⟨z, hxz, hz⟩ := exists_between (show x < (1 : ℝ) from hx)
    exact (not_le_of_gt hxz) (hmax (z, y) hz)
  rw [horizontal.toExposed_add, noMax, Set.empty_add]
