/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SparseDetailedBalanceComplexity

/-! # Binary-load boundary cases for the sparse detailed-balance family -/

namespace DomainsTest.Biology.Dynamics.SparseDetailedBalanceComplexity

open Domains.Biology.Dynamics.BalancedRealizationLP MetaMathlibExt
open MetaMathlibExt.Complexity.NPComplete.Partition

-- Zero loads do not create spurious edges or prevent an even split.
example : sparseSupplyDecision (BitstringEncoding.bitEncode ([0, 3, 3] : List ℕ)) = true := by
  rw [sparseSupplyDecision_eq_partition, partitionDec_bitEncode]
  exact ⟨[3], by decide, rfl⟩

-- An odd total cannot meet the two equal receiver demands with the pair budget.
example : sparseSupplyDecision (BitstringEncoding.bitEncode ([0, 3, 4] : List ℕ)) ≠ true := by
  rw [sparseSupplyDecision_eq_partition, Ne, partitionDec_bitEncode]
  rintro ⟨w, _, h⟩
  change w.sum * 2 = 7 at h
  omega

end DomainsTest.Biology.Dynamics.SparseDetailedBalanceComplexity
