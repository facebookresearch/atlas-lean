/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd

/-! Tests for the unique optimal 2-regular simple stack on an odd number of vertices.

* `kSaturatedCount_zero_of_odd` at the non-degenerate odd values `5` and `7`.
* The corollary `saturatedCount 2 5 2 = 1` through `kSaturatedCount_eq`. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

example : kSaturatedCount 0 5 = 1 := kSaturatedCount_zero_of_odd 5 ⟨2, rfl⟩

example : kSaturatedCount 0 7 = 1 := kSaturatedCount_zero_of_odd 7 ⟨3, rfl⟩

example : saturatedCount 2 5 2 = 1 := by
  have h := kSaturatedCount_eq 0 5 (by omega)
  have h2 : (5 - 1) / 2 - 0 = 2 := by omega
  rw [h2, kSaturatedCount_zero_of_odd 5 ⟨2, rfl⟩] at h
  exact h.symm

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd
