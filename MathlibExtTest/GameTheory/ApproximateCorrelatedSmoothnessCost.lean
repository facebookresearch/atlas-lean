/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ApproximateCorrelatedSmoothnessCost

/-!
# Tests for the smoothness bound on approximate correlated equilibria

The bundled bound specializes to its first conjunct for any comparison profile.
-/

namespace MathlibExtTest.GameTheory.ApproximateCorrelatedSmoothnessCost

open MathlibExt.GameTheory.NoRegretDynamics (IsSmooth socialCost)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsSwitchingCorrelatedEq)

example {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {cost : ι → (∀ i, S i) → ℝ} {σ : (∀ i, S i) → ℝ} {ε : ι → ℝ}
    {lam mu : ℝ} (hsm : IsSmooth cost lam mu) (hmu : mu < 1)
    (hnn : ∀ s, 0 ≤ socialCost cost s) (hσ : IsSwitchingCorrelatedEq cost σ ε)
    (t : ∀ i, S i) :
    ∑ s, σ s * socialCost cost s ≤ (lam * socialCost cost t + ∑ i, ε i) / (1 - mu) :=
  (MetaMathlibExt.smoothness_bounds_approxCorrelatedEq_cost hsm hmu hnn hσ).1 t

end MathlibExtTest.GameTheory.ApproximateCorrelatedSmoothnessCost
