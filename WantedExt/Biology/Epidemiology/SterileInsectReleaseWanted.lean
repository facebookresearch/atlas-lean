/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SterileInsectRelease
public import Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne
public import Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium

/-!
# Sterile insect releases: global stability and the interval observer

The model, its equilibria, the global exponential stability of extinction for `𝒩 < 1`, the
apparent-reproduction-number criterion and the state, robust and observer-based feedback laws are
in `Domains.Biology.Epidemiology.SterileInsectRelease`,
`globallyStable_zero_of_offspringNumber_eq_one` is proved in
`Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne`, and
`globallyStable_positiveEquilibrium` is proved in
`Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium`.
Recorded here is the remaining part of Bliman's Theorem 6, for solutions in the nonnegative
orthant:

* for a solution of the clamped system (16a) and a trajectory of the interval observer (16b) with
  gain `ω_M ≥ 0`, driven by the measured male count `M + M_s`: if `E ≤ E^U`, `M ≤ M^U`,
  `F ≤ F^U` and `0 ≤ M_s^L ≤ M_s` at `t = 0`, then these inequalities hold for every `t ≥ 0`.
-/

@[expose] public section

open Filter Topology Real

namespace WantedExt.Biology.Epidemiology.SterileInsectReleaseWanted

open Domains.Biology.Epidemiology.SterileInsectRelease

/-- **The interval observer keeps its order.** Let `(E, M, F, Ms)` solve the clamped system
(16a) with release rate `u` in the nonnegative orthant, and let `(EU, MU, FU, MsL)` be a
trajectory of the interval observer (16b) with gain `ωM ≥ 0`, driven by the measured total male
count `M t + Ms t`. If `E 0 ≤ EU 0`, `M 0 ≤ MU 0`, `F 0 ≤ FU 0` and `0 ≤ MsL 0 ≤ Ms 0`, then
`E t ≤ EU t`, `M t ≤ MU t`, `F t ≤ FU t` and `0 ≤ MsL t ≤ Ms t` for every `t ≥ 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Theorem 6 and Eqs. (16) and (18). -/
theorem_wanted observer_order {p : Params} {u E M F Ms EU MU FU MsL : ℝ → ℝ} {ωM : ℝ}
    (h : IsClampedSolution p u E M F Ms)
    (hobs : IsObserver p ωM u (fun t => M t + Ms t) EU MU FU MsL) (hωM : 0 ≤ ωM)
    (hE : E 0 ≤ EU 0) (hM : M 0 ≤ MU 0) (hF : F 0 ≤ FU 0) (hMs : MsL 0 ≤ Ms 0)
    (hMsL : 0 ≤ MsL 0) :
    ∀ t, 0 ≤ t → E t ≤ EU t ∧ M t ≤ MU t ∧ F t ≤ FU t ∧ MsL t ≤ Ms t ∧ 0 ≤ MsL t

end WantedExt.Biology.Epidemiology.SterileInsectReleaseWanted
