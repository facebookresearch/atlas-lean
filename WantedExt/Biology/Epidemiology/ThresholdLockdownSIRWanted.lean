/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SinglePeakSIR
public import Domains.Biology.Epidemiology.ThresholdLockdownSIR
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Threshold-triggered lockdown in the SIR model and its sliding plateau

The SIR model with the discontinuous lockdown policy `f(y) = β` for `y < k` and `f(y) = β̄` for
`y ≥ k` (`lockdownContact`, `lockdownField` in
`Domains.Biology.Epidemiology.ThresholdLockdownSIR`), whose solutions are taken in the sense of
Filippov (`IsFilippovSolution` in `MathlibExt.Analysis.ODE.FilippovSolution`). The four regimes of
Theorem 2 of Alutto, Como and Fagnani are stated below as one wanted theorem.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ThresholdLockdownSIRWanted

open Set Filter Real
open scoped Topology
open MathlibExt.Analysis.ODE.FilippovSolution
open Domains.Biology.Epidemiology.ThresholdLockdownSIR
open WantedExt.Biology.SinglePeakSIRWanted (IsFeedbackSolution)

/-- **Threshold-triggered lockdown in the SIR model and its sliding plateau.** Let `γ > 0` and
`0 < β̄ < β`, write `ρ = γ / β` and `ρ̄ = γ / β̄` (so `ρ < ρ̄`), and let `(x, y, z)` be a Filippov
solution on `[0, ∞)` (`IsFilippovSolution`) of the SIR system `x' = -x y f(y)`,
`y' = x y f(y) - γ y`, `z' = γ y` with the threshold contact rate `f(y) = β` for `y < k` and
`f(y) = β̄` for `y ≥ k` (`lockdownField`), started at `(1 - ε, ε, 0)` with `ε > 0` and
`(1 - ε) / ρ > 1`. Let `M = uncontrolledPeak ε ρ` be the uncontrolled peak
`1 - ρ + ρ ln ρ - ρ ln (1 - ε)` and `m = lockdownFloor ε ρ ρ̄` the value
`1 - ρ̄ + ρ ln (ρ̄ / (1 - ε))` if `ρ̄ ≤ 1 - ε` and `ε` if `1 - ε < ρ̄`. Then:

1. If `M < k`, the threshold is never reached, `(x, y, z)` solves the uncontrolled `β`-SIR model
   and the peak of `y` is `M`.
2. If `m < k < M`, there are times `0 < t₁ < t₂` with `y = k` on `[t₁, t₂]` (a plateau sliding
   along the threshold), `y` increasing on `[0, t₁]` and decreasing to `0` on `[t₂, ∞)`; the peak
   is exactly `k`.
3. If `ρ̄ < 1 - ε` and `ε ≤ k ≤ m`, the infection curve has a single peak at some `t₁ > 0`
   followed by monotone decay to `0`, and its maximum is
   `M(ε, ρ̄) + (ρ̄ - ρ) ln ((1 - ε) / x(k))`, where `x(k) ∈ (ρ, 1 - ε]` is the root of
   `x - ρ ln x + ρ ln (1 - ε) + k - 1 = 0` (the susceptible fraction at which the uncontrolled
   orbit first crosses `y = k`; it equals `1 - ε` exactly when `k = ε`). The root equation has the
   signs of the two logarithmic terms as the page states them, not as in equation (10) of the
   source.
4. If `1 - ε < ρ̄` and `k = ε` (so `k = m`), the solution slides along `y = ε` from `t = 0` until
   `x` reaches `ρ`, then `y` decreases to `0`, and the maximum of `y` is `ε` (a plateau, not a
   single peak); the source's Theorem 2(c) applies the formula of item 3 to this case too, which
   would give `M(ε, ρ̄) > ε`.

Source: M. Alutto, G. Como and F. Fagnani, "On SIR epidemic models with feedback-controlled
interactions and network effects", arXiv:2105.01538, Section 3, Theorem 2 and Remark 2,
https://doi.org/10.48550/arXiv.2105.01538; published in CDC 2021, pp. 5562–5567,
https://doi.org/10.1109/CDC45484.2021.9683007. The corrections to equation (10) and to item 4 are
derived on the page, not in the source. -/
theorem_wanted threshold_triggered_lockdown_in_the_sir_model
    {β β' γ ε k ρ ρ' : ℝ} {x y z : ℝ → ℝ}
    (hγ : 0 < γ) (hβ' : 0 < β') (hββ' : β' < β) (hε : 0 < ε)
    (hρ : ρ = γ / β) (hρ' : ρ' = γ / β') (hR : ρ < 1 - ε)
    (hsol : IsFilippovSolution (lockdownField β β' γ k) fun t => (x t, y t, z t))
    (h0 : (x 0, y 0, z 0) = (1 - ε, ε, 0)) :
    (uncontrolledPeak ε ρ < k →
      (∀ t, 0 ≤ t → y t < k) ∧ IsFeedbackSolution (fun _ => β) γ x y z ∧
        IsGreatest (y '' Ici 0) (uncontrolledPeak ε ρ)) ∧
    (lockdownFloor ε ρ ρ' < k → k < uncontrolledPeak ε ρ →
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ (∀ t ∈ Icc t₁ t₂, y t = k) ∧
        MonotoneOn y (Icc 0 t₁) ∧ AntitoneOn y (Ici t₂) ∧ Tendsto y atTop (𝓝 0) ∧
        IsGreatest (y '' Ici 0) k) ∧
    (ρ' < 1 - ε → ε ≤ k → k ≤ lockdownFloor ε ρ ρ' →
      ∃ t₁ : ℝ, 0 < t₁ ∧ MonotoneOn y (Icc 0 t₁) ∧ AntitoneOn y (Ici t₁) ∧
        Tendsto y atTop (𝓝 0) ∧
        ∃ xk ∈ Ioc ρ (1 - ε), xk - ρ * log xk + ρ * log (1 - ε) + k - 1 = 0 ∧
          IsGreatest (y '' Ici 0) (uncontrolledPeak ε ρ' + (ρ' - ρ) * log ((1 - ε) / xk))) ∧
    (1 - ε < ρ' → k = ε →
      ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Icc 0 T, y t = ε) ∧ x T = ρ ∧ AntitoneOn y (Ici T) ∧
        Tendsto y atTop (𝓝 0) ∧ IsGreatest (y '' Ici 0) ε)

end WantedExt.Biology.Epidemiology.ThresholdLockdownSIRWanted
