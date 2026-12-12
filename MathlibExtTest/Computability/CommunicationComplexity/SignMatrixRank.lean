/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.SignMatrixRank

open MathlibExt.Computability.CommunicationComplexity

-- The comparison includes constant functions, even though their Boolean matrix may have rank zero.
example (f : Unit → Unit → Bool) :
    let S : Matrix Unit Unit ℝ := fun x y => Discrepancy.bitSign (f x y)
    |(S.rank : ℤ) - (Protocol.commMatrix ℝ f).rank| ≤ 1 := by
  obtain ⟨h, one⟩ := rank_sign_encoding_sub_rank_le_one f
  simpa only [one, Nat.cast_one] using h
