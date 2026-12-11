/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SemiDiscreteSISScheme
import Mathlib.Tactic.NormNum

/-! # Tests for the semi-discrete exponential scheme for the stochastic SIS model -/

namespace DomainsTest.Biology.Epidemiology.SemiDiscreteSISScheme

open WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
open scoped NNReal

-- The scheme starts at the transformed initial value `I₀ / (K - I₀)`.
example (B : ℝ≥0 → Unit → ℝ) (Δ : ℝ≥0) :
    schemeX B 4 1 0 1 1 1 Δ 0 () = 1 / 3 := by
  norm_num [schemeX]

-- Transforming back the initial value recovers `I₀`: `K X̂_0 / (1 + X̂_0) = I₀`.
example (B : ℝ≥0 → Unit → ℝ) (Δ : ℝ≥0) :
    schemeY 4 (schemeX B 4 1 0 1 1 1 Δ) 0 () = 1 := by
  norm_num [schemeY, schemeX]

-- With step size `Δ = 0` and no noise, one step multiplies `X̂_0 = 1` by `e^0 = 1`.
example (B : ℝ≥0 → Unit → ℝ) :
    schemeX B 1 1 0 0 0 (1 / 2) 0 1 () = 1 := by
  norm_num [schemeX, sisPhi, sisEta]

-- The grid point `t_3` for step `1 / 2` is `3 / 2`.
example : gridPt (1 / 2) 3 = 3 / 2 := by
  norm_num [gridPt]

end DomainsTest.Biology.Epidemiology.SemiDiscreteSISScheme
