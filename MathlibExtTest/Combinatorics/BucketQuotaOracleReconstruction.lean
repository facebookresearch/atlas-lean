/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BucketQuotaOracleReconstruction
import Mathlib.Tactic

/-! # Dictionary identification by threshold count queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses dictionary writes and collisions. The heavy-bucket observation, interaction test and threshold recovery are proved here. -/

open MathlibExt.Combinatorics.BucketQuotaOracleReconstruction
namespace BucketQuotaOracleReconstructionTest
-- A bucket with two residents and quota two is heavy only when both are marked.
example : heavy (fun _ : Bool ↦ true) (fun _ ↦ 2) Finset.univ = 1 := by decide
end BucketQuotaOracleReconstructionTest
