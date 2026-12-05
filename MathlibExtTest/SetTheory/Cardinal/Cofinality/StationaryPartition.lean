/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Cardinal.Cofinality.StationaryPartition

/-! # Tests for Ulam's stationary splitting theorem -/

open Cardinal Set

namespace MathlibExtTest.SetTheory.StationaryPartition

private noncomputable abbrev FirstUncountable := (Order.succ (ℵ₀ : Cardinal.{0})).ord.ToType

-- A proper stationary subset: every part of the partition is nonempty and avoids the cutoff.
example (a : FirstUncountable) :
    ∃ t : FirstUncountable → Set FirstUncountable,
      (∀ i, IsStationary (t i) ∧ (t i).Nonempty ∧ a ∉ t i) ∧
      (Pairwise fun i j => Disjoint (t i) (t j)) ∧ (⋃ i, t i) = Ioi a := by
  have : NoMaxOrder FirstUncountable := Cardinal.noMaxOrder (Order.le_succ ℵ₀)
  have htail : IsStationary (Ioi a) := by
    intro C hC
    obtain ⟨x, hxC, _⟩ := (hC.inter_Ioi a).isCofinal a
    exact ⟨x, hxC.2, hxC.1⟩
  obtain ⟨t, ht, hd, hu⟩ := Ordinal.exists_isStationary_partition_of_succ (κ := ℵ₀) le_rfl htail
  refine ⟨t, ?_, hd, hu⟩
  intro i
  refine ⟨ht i, (ht i).nonempty, fun ha => ?_⟩
  have h : a ∈ ⋃ j, t j := mem_iUnion.mpr ⟨i, ha⟩
  rw [hu] at h
  exact lt_irrefl a h

end MathlibExtTest.SetTheory.StationaryPartition
