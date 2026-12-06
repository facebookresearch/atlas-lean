/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Set.Finite.Basic
import MathlibExt.Combinatorics.WythoffPassPPositionEquivalence

namespace MetaMathlibExt

-- The pass cannot be used at the origin, but the extra stone can be removed there.
example : wythoffPassGrundy 0 0 true = 0 ∧ wythoffPlusStoneGrundy 0 0 true = 1 :=
  ⟨wythoffPassGrundy_zero_zero true, wythoffPlusStoneGrundy_zero_zero_true⟩

-- At the first point outside the corner on the horizontal axis, taking all nine stones
-- reaches the origin with the pass still available. Thus the mex cannot be zero.
example : wythoffExtraMoveGrundy true 9 0 true ≠ 0 := by
  have hterminal : wythoffExtraMoveGrundy true 0 0 true = 0 := by
    rw [wythoffExtraMoveGrundy_eq]
    refine Nat.sInf_eq_zero.mpr (Or.inl ?_)
    exact ⟨fun _ hu => by omega, fun _ hv => by omega, fun _ ht htx => by omega,
      fun _ h => by simp at h⟩
  rw [wythoffExtraMoveGrundy_eq]
  intro hz
  rcases Nat.sInf_eq_zero.mp hz with hzero | hempty
  · exact hzero.1 0 (by decide) hterminal
  · let values := ((Finset.range 9).image fun u => wythoffExtraMoveGrundy true u 0 true) ∪
      {wythoffExtraMoveGrundy true 9 0 false}
    obtain ⟨m, hm⟩ := values.exists_notMem
    have hm' : ∀ u < 9, wythoffExtraMoveGrundy true u 0 true ≠ m := fun u hu he =>
      hm (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, he⟩))
    have hpass : wythoffExtraMoveGrundy true 9 0 false ≠ m := fun he =>
      hm (Finset.mem_union_right _ (Finset.mem_singleton.mpr he.symm))
    apply Set.notMem_empty m
    rw [← hempty]
    exact ⟨hm', fun _ hv => by omega, fun _ ht _ hty => by omega, fun _ _ => hpass⟩

-- The public equivalence applies on both edges of the complement of the corner.
example : wythoffPassGrundy 9 0 true = 0 ↔ wythoffPlusStoneGrundy 9 0 true = 0 :=
  wythoffPassGrundy_eq_zero_iff_plusStone 9 0 (Or.inl le_rfl)

example : wythoffPassGrundy 0 9 true = 0 ↔ wythoffPlusStoneGrundy 0 9 true = 0 :=
  wythoffPassGrundy_eq_zero_iff_plusStone 0 9 (Or.inr le_rfl)

end MetaMathlibExt
