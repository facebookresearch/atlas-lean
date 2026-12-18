/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tiling.PeriodicTilingSet
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Tests for periodic sets in an abelian group

The even integers are periodic, through their invariance under the multiples of `2`; the
singleton `{0}` of `ℤ` is not, since only the trivial subgroup fixes it and that subgroup has
infinite index; and in a finite group every set is periodic.
-/

namespace MathlibExtTest.Combinatorics.Tiling.PeriodicTilingSet

open scoped Pointwise
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

-- The even integers are invariant under the multiples of 2, a subgroup of index 2.
example : IsPeriodicTilingSet {n : ℤ | Even n} := by
  refine isPeriodicTilingSet_iff_exists_forall_vadd_eq.mpr
    ⟨AddSubgroup.zmultiples 2, ?_, fun h hh => ?_⟩
  · rw [AddSubgroup.finiteIndex_iff, Int.index_zmultiples]
    decide
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
    ext x
    simp only [Set.mem_vadd_set, Set.mem_ofPred_eq, vadd_eq_add, smul_eq_mul]
    constructor
    · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
      exact ⟨k + m, by omega⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m + m - k * 2, ⟨m - k, by omega⟩, by omega⟩

-- Only the trivial subgroup fixes `{0}`, and it has infinite index in `ℤ`.
example : ¬ IsPeriodicTilingSet ({0} : Set ℤ) := by
  rw [isPeriodicTilingSet_iff_exists_forall_vadd_eq]
  rintro ⟨H, hH, hinv⟩
  have hbot : H = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall H).mpr fun h hh => ?_
    have h0 := hinv h hh
    rwa [Set.vadd_set_singleton, vadd_eq_add, add_zero, Set.singleton_eq_singleton_iff] at h0
  subst hbot
  have : Finite ℤ := AddSubgroup.finiteIndex_bot_iff.mp hH
  exact not_finite ℤ

-- In a finite group the trivial subgroup has finite index, so every set is periodic.
example (A : Set (ZMod 6)) : IsPeriodicTilingSet A := by
  classical
  refine ⟨⊥, inferInstance, A.toFinset, ?_⟩
  ext x
  simp

end MathlibExtTest.Combinatorics.Tiling.PeriodicTilingSet
