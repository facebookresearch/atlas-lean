/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LatentReservoirDecay
import Mathlib.Tactic.NormNum

/-!
# Tests for the decay of the latent reservoir

With `d_L = 1`, `a = 1/2` and `p = 1/2` the net decay rate is `δ = 1`. Doubling it needs
`φ = 1 + δ / a = 3` or `θ = δ / p = 2`.
-/

namespace DomainsTest.Biology.Epidemiology.LatentReservoirDecay

open MathlibExt.Biology.Epidemiology.LatentReservoir

example : (1 : ℝ) + 1 / 2 - 1 / 2 = 1 := by norm_num

example (L : ℝ → ℝ)
    (hL : ∀ t, HasDerivAt L (1 / 2 * L t - 1 / 2 * L t - 1 * L t) t) :
    Real.log 2 / (1 + 3 * (1 / 2) - 1 / 2) = Real.log 2 / (1 + 1 / 2 - 1 / 2) / 2 :=
  ((latentReservoir_decay (1 / 2) (1 / 2) 1 (L 0) L hL rfl).2.2.2.1 (by norm_num)
    (by norm_num) 3).2 (by norm_num)

end DomainsTest.Biology.Epidemiology.LatentReservoirDecay
