/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.NoHomogeneousSetOfSuccessor
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Tests for no homogeneous set of successor cardinality

Instantiations of `not_partitionRelation_two_power_of_aleph0_le` at `ℵ₀` and `ℵ₁`,
covering both conjuncts: no homogeneous `ℵ₁`-set for pairs from `2 ^ ℵ₀`, failure of
Ramsey's theorem for pairs at `ℵ₁`, and the analogues at `ℵ₁`.
-/

@[expose] public section

open Cardinal
open MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

namespace MathlibExtTest.SetTheory.NoHomogeneousSetOfSuccessor

/-- No homogeneous `ℵ₁`-set for pairs from `2 ^ ℵ₀`. -/
theorem two_power_aleph0_no_homogeneous_aleph1 :
    ¬ MetaMathlibExt.PartitionRelation ((2 : Cardinal) ^ ℵ₀) 2 2 (fun _ ↦ ℵ₁) := by
  have h := (not_partitionRelation_two_power_of_aleph0_le ℵ₀ le_rfl).1
  rwa [Cardinal.succ_aleph0] at h

/-- Ramsey's theorem for pairs fails at `ℵ₁`: `ℵ₁ ↛ (ℵ₁)²₂`. -/
theorem ramsey_pairs_fails_at_aleph1 :
    ¬ MetaMathlibExt.PartitionRelation ℵ₁ 2 2 (fun _ ↦ ℵ₁) := by
  have h := (not_partitionRelation_two_power_of_aleph0_le ℵ₀ le_rfl).2
  rwa [Cardinal.succ_aleph0] at h

/-- No homogeneous `(ℵ₁)⁺`-set for pairs from `2 ^ ℵ₁`. -/
theorem two_power_aleph1_no_homogeneous :
    ¬ MetaMathlibExt.PartitionRelation ((2 : Cardinal) ^ ℵ₁) 2 2
      (fun _ ↦ Order.succ ℵ₁) :=
  (not_partitionRelation_two_power_of_aleph0_le ℵ₁ Cardinal.aleph0_lt_aleph_one.le).1

/-- No homogeneous `(ℵ₁)⁺`-set for pairs from `(ℵ₁)⁺`. -/
theorem succ_aleph1_no_homogeneous :
    ¬ MetaMathlibExt.PartitionRelation (Order.succ ℵ₁) 2 2
      (fun _ ↦ Order.succ ℵ₁) :=
  (not_partitionRelation_two_power_of_aleph0_le ℵ₁ Cardinal.aleph0_lt_aleph_one.le).2

end MathlibExtTest.SetTheory.NoHomogeneousSetOfSuccessor
