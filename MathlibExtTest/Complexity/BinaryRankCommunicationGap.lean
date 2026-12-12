/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryRankCommunicationGap

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol Discrepancy

example : (commMatrix (ZMod 2) (innerProduct 9)).rank = 9 := (binary_rank_communication_gap.{0} 9).1

example {R : Type*} [Fintype R] [Nonempty R] (P : PublicCoinProtocol (Bits 8) (Bits 8) R)
    (err : ∀ x y, (P.errorProb (innerProduct 8) x y : ℝ) ≤ 1/3) : (8:ℝ)/4 ≤ P.cost :=
  (binary_rank_communication_gap 8).2 P (by decide) err
