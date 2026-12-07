/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SterileInsectRelease

/-!
# Sterile insect releases: global stability and the interval observer

The model, its equilibria, the global exponential stability of extinction for `𝒩 < 1`, the
apparent-reproduction-number criterion and the state, robust and observer-based feedback laws are
in `Domains.Biology.Epidemiology.SterileInsectRelease`. Recorded here are the remaining parts of
Bliman's Theorems 1 and 6, for solutions in the nonnegative orthant:

* when `𝒩 = 1`, global asymptotic stability of the extinction state;
* when `𝒩 > 1`, convergence to the positive equilibrium of every solution with `E(0) ≠ 0` or
  `F(0) ≠ 0`, and local exponential stability of that equilibrium;
* for a solution of the clamped system (16a) and a trajectory of the interval observer (16b) with
  gain `ω_M ≥ 0`, driven by the measured male count `M + M_s`: if `E ≤ E^U`, `M ≤ M^U`,
  `F ≤ F^U` and `0 ≤ M_s^L ≤ M_s` at `t = 0`, then these inequalities hold for every `t ≥ 0`.
-/

@[expose] public section

open Filter Topology Real

namespace WantedExt.Biology.Epidemiology.SterileInsectReleaseWanted

open Domains.Biology.Epidemiology.SterileInsectRelease

/-- **Global stability of extinction at `𝒩 = 1`.** Let `offspringNumber p = 1`. Then the
extinction state is Lyapunov stable for the solutions of the uncontrolled system in the
nonnegative orthant: for every `ε > 0` there is `δ > 0` such that every solution with
`E 0 + M 0 + F 0 < δ` satisfies `E t + M t + F t < ε` for every `t ≥ 0`. Moreover every such
solution tends to the extinction state: `E t`, `M t` and `F t` tend to `0` as `t → ∞`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
theorem_wanted globallyStable_zero_of_offspringNumber_eq_one {p : Params}
    (hN : offspringNumber p = 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ E M F : ℝ → ℝ, IsSolution p E M F → E 0 + M 0 + F 0 < δ →
      ∀ t, 0 ≤ t → E t + M t + F t < ε) ∧
    ∀ E M F : ℝ → ℝ, IsSolution p E M F →
      Tendsto E atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 0) ∧ Tendsto F atTop (𝓝 0)

/-- **Global stability of the positive equilibrium when `𝒩 > 1`.** Let
`1 < offspringNumber p` and write `(E*, M*, F*) = positiveEquilibrium p`. Every solution of the
uncontrolled system in the nonnegative orthant with `E 0 ≠ 0` or `F 0 ≠ 0` tends to
`(E*, M*, F*)`. Moreover the equilibrium is exponentially stable: there are `δ > 0`, `C` and
`lam > 0` such that every such solution with `|E 0 - E*| + |M 0 - M*| + |F 0 - F*| < δ`
satisfies, for every `t ≥ 0`,

`|E t - E*| + |M t - M*| + |F t - F*| ≤ C e^{-lam t} (|E 0 - E*| + |M 0 - M*| + |F 0 - F*|)`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1 and Eq. (3). -/
theorem_wanted globallyStable_positiveEquilibrium {p : Params} (hN : 1 < offspringNumber p) :
    (∀ E M F : ℝ → ℝ, IsSolution p E M F → (E 0 ≠ 0 ∨ F 0 ≠ 0) →
      Tendsto E atTop (𝓝 (positiveEquilibrium p).1) ∧
      Tendsto M atTop (𝓝 (positiveEquilibrium p).2.1) ∧
      Tendsto F atTop (𝓝 (positiveEquilibrium p).2.2)) ∧
    ∃ δ C lam : ℝ, 0 < δ ∧ 0 < lam ∧ ∀ E M F : ℝ → ℝ, IsSolution p E M F →
      |E 0 - (positiveEquilibrium p).1| + |M 0 - (positiveEquilibrium p).2.1| +
          |F 0 - (positiveEquilibrium p).2.2| < δ →
      ∀ t, 0 ≤ t →
        |E t - (positiveEquilibrium p).1| + |M t - (positiveEquilibrium p).2.1| +
            |F t - (positiveEquilibrium p).2.2| ≤
          C * exp (-lam * t) * (|E 0 - (positiveEquilibrium p).1| +
            |M 0 - (positiveEquilibrium p).2.1| + |F 0 - (positiveEquilibrium p).2.2|)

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
