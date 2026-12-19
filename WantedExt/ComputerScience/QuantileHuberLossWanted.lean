/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.UnitInterval

/-!
# Quantile Huber loss (wanted statement)

The asymmetric Huber loss for quantile regression, from Dabney et al., AAAI 2018,
Equations (9) and (10). For `κ > 0` and `τ ∈ [0, 1]`, `ρ^κ_τ(u) = |τ - δ_{u<0}| * L_κ(u)/κ`
with Huber loss `L_κ` as below. The `δ` convention follows the quantile regression loss.
-/

namespace Cslib.MachineLearning.QuantileRegression

/-- **Quantile Huber loss.** Let `κ > 0` and `τ ∈ [0, 1]` (as `τ : unitInterval`).
The Huber loss is `L_κ(u) = if |u| ≤ κ then 1/2 * u^2 else κ * (|u| - 1/2 * κ)` for `u : ℝ`,
and the quantile Huber loss is `ρ^κ_τ(u) = |τ - δ_{u < 0}| * (L_κ(u) / κ)`, where `δ_{u < 0}`
is `1` if `u < 0` and `0` otherwise, following the convention of `checkFunction`.

Source: W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement
Learning With Quantile Regression*, AAAI 2018, Equations (9) and (10) (p. 2895),
doi:10.1609/aaai.v32i1.11791. The formula follows the proceedings; arXiv:1710.10044v1
prints Equation (10) without the division by `κ`. -/
public def_wanted quantileHuberLoss (κ : ℝ) (hκ : 0 < κ) (τ : unitInterval) (u : ℝ) :
    {r : ℝ // r = |(τ : ℝ) - (if u < 0 then 1 else 0)| * ((if |u| ≤ κ then 1/2 * u^2 else κ *
      (|u| - 1/2 * κ)) / κ)}

end Cslib.MachineLearning.QuantileRegression
