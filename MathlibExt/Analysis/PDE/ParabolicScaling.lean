/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Coefficients of a parabolically scaled weak balance -/

@[expose] public section

open Filter Topology

namespace ParabolicScaling

/-- Suppose `ε² L(ε) = R(ε) + ε W(ε)` for all sufficiently small positive `ε`, and the
three scalar functions have finite right limits at zero equal to their values there. Then
`R(0) = 0` and the first-order coefficient `−R(ε)/ε` tends to `W(0)`. No differentiability
in the scaling parameter or convergent power series is required.

Sources: Coefficient comparison in Zhigun and Rajendran, arXiv:2308.05676v2, §3.3,
(3.13)–(3.14); scalar right-limit formulation derived here. -/
theorem balanceCoefficients (L R W : ℝ → ℝ)
    (hL : Tendsto L (𝓝[>] 0) (𝓝 (L 0))) (hR : Tendsto R (𝓝[>] 0) (𝓝 (R 0)))
    (hW : Tendsto W (𝓝[>] 0) (𝓝 (W 0)))
    (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ 2 * L e = R e + e * W e) :
    R 0 = 0 ∧ Tendsto (fun e => -R e / e) (𝓝[>] 0) (𝓝 (W 0)) := by
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun e => e ^ 2 * L e - e * W e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.pow 2).mul hL).sub (hid.mul hW)
  have hu : Tendsto (fun e => W e - e * L e) (𝓝[>] 0) (𝓝 (W 0)) := by
    simpa using hW.sub (hid.mul hL)
  constructor
  · apply tendsto_nhds_unique hR (ht.congr' _)
    filter_upwards [h] with e he
    linarith only [he]
  · apply hu.congr'
    filter_upwards [h, self_mem_nhdsWithin] with e he hpos
    apply (eq_div_iff (ne_of_gt (show 0 < e from hpos))).2
    nlinarith only [he]

end ParabolicScaling
