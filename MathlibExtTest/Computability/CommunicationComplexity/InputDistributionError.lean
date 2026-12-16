/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.InputDistributionError

open MathlibExt.Computability.CommunicationComplexity

open Convexity

-- Detection of a single hard input needs no independence between the two players' inputs.
example (P : RandomizedProtocol Bool Bool) (f : Bool → Bool → Bool) {ε : ℝ}
    (h : ε < P.error f false true) : ∃ μ : StdSimplex ℝ (Bool × Bool),
      ε < ∑ z : Bool × Bool, μ.weights z * P.error f z.1 z.2 := by
  by_contra! havg
  exact h.not_ge ((pointwise_error_le_iff_all_distributions P f ε).mpr havg false true)
