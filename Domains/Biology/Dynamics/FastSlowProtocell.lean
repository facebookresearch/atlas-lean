/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fitness and steady density of the fast–slow protocell model

The protocell-level reproduction rate `G_FS(x) = x - η x²` and the unnormalized Beta-type steady
density of the fast–slow protocell PDE of Cooney, Rossine, Morris and Levin (Bulletin of
Mathematical Biology 84 (2022), 109). The long-time result is stated in
`WantedExt.Biology.FastSlowProtocellWanted`; these definitions keep its namespace, so their names do
not change.
-/

@[expose] public section

namespace WantedExt.Biology.FastSlowProtocellWanted

/-- Protocell-level reproduction rate for the fast–slow model:
`G_FS(x) = x - η * x ^ 2`, where `x ∈ [0, 1]` is the slow-gene fraction of a protocell
and `η ∈ [0, 1]` tunes complementarity between the gene types. -/
def fastSlowFitness (η x : ℝ) : ℝ := x - η * x ^ 2

/-- Unnormalized steady-state density for the fast–slow protocell PDE:
`x ^ ((λ / s) * (1 - η) - θ - 1) * (1 - x) ^ (θ - 1) * exp(-λ * η * x / s)`. -/
noncomputable def protocellSteadyDensity (s η lam θ x : ℝ) : ℝ :=
  Real.rpow x ((lam / s) * (1 - η) - θ - 1) *
    Real.rpow (1 - x) (θ - 1) * Real.exp (-(lam * η * x / s))

end WantedExt.Biology.FastSlowProtocellWanted
