/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreePartyGIPDiscrepancy

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open BooleanCube

example (A B C : BoolCube 2 → BoolCube 2 → Bool) :
    |𝔼 x, 𝔼 y, 𝔼 z, if A x y && B x z && C y z then
      ∏ i, if x i && y i && z i then (-1:ℝ) else 1 else 0| ^ 4 ≤ (3/4:ℝ)^2 :=
  three_party_gip_discrepancy A B C
