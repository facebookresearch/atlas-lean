/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VivaxTransmissionCalibration
public import Mathlib.Algebra.Polynomial.Roots

/-! # Uniqueness of the calibrated transmission rate of a *Plasmodium vivax* model -/

@[expose] public section

open Polynomial Domains.Biology.Epidemiology.VivaxTransmissionCalibration

namespace WantedExt.Biology.Epidemiology.VivaxTransmissionCalibrationWanted

/-- **Uniqueness of the calibrated transmission rate.** Consider the *Plasmodium vivax* model of
`Domains.Biology.Epidemiology.VivaxTransmissionCalibration`, with blood-stage clearance rate
$r > 0$, liver-stage clearance rate $\gamma_L \ge 0$, relapse frequency $f \ge 0$, a proportion
$\alpha \in [0, 1)$ of new infections effectively treated and a proportion $\beta \ge 0$ of
those also receiving radical cure. Let $h$ be the observed incidence, $\rho$ the observation
rate and $p \ge 0$ the observed proportion of imported cases, with
$$0 < h < \frac{\rho r}{1 - \alpha}$$
(so $\rho > 0$). Let $I^* = h(1 - \alpha)/(\rho r)$, which lies in $(0, 1)$, let
$\delta = ph/(\rho(1 - I^*)) \ge 0$, and let $P$ be the cubic of `calibrationPoly` built from
$I^*$ and $\delta$ (the source's Eq. (17)). Then:

1. $P$ has at most one positive real root, counting multiplicity;
2. if $P$ has at least two nonnegative real roots, counting multiplicity, then
   $\alpha\beta f = 0$, $\gamma_L = 0$ and $\delta = 0$;
3. the transmission rate consistent with the observations is unique: if
   $(\lambda_1, \delta_1, x_1)$ and $(\lambda_2, \delta_2, x_2)$ are calibrated equilibria
   (`IsCalibratedEquilibrium`: equilibria of the model's Eqs. (1)–(4) whose proportions sum to
   $1$, with observed incidence $h$ and $ph = \rho\delta_i(1 - I)$) with $\lambda_1 > 0$ and
   $\lambda_2 > 0$, then $\lambda_1 = \lambda_2$. No sign condition is imposed on the states.

The bounds $\beta \le 1$ and $\rho \le 1$ of the source's Table 1, and $p \le 1$, are not
needed: $P$ depends on $\beta$ only through $\alpha\beta$, and on $\rho$ and $p$ only through
$I^*$ and $\delta$.

Source: C. Champagne et al., Math. Biosci. 343 (2022) 108750, Theorem 1 with its proof in
Appendix A, and Sections 3.1 and 3.2. The source states Theorem 1 under $h > 0$, $r > 0$ and
$\alpha < 1$ alone, which do not give $I^* < 1$; its Section 3.2 adds $h < \rho r/(1 - \alpha)$.
It states clause 2 with $\alpha\beta = \gamma_L = \delta = 0$, which fails for $f = 0$: its
proof finds, for $f = 0$ and $\gamma_L = \delta = 0$, the roots $0$ and
$r/((1 - \alpha)(1 - I^*))$ whatever $\alpha\beta$ is. The source does not state clause 3 as a
theorem; its Section 3.1 shows that the transmission rate of every such equilibrium is a root
of $P$, which `IsCalibratedEquilibrium.eval_calibrationPoly` proves. -/
theorem_wanted transmissionRate_unique (θ : Params) {ρ h p : ℝ} (hr : 0 < θ.r) (hα0 : 0 ≤ θ.α)
    (hα1 : θ.α < 1) (hβ : 0 ≤ θ.β) (hγ : 0 ≤ θ.γL) (hf : 0 ≤ θ.f) (hh : 0 < h)
    (hhρ : h < ρ * θ.r / (1 - θ.α)) (hp : 0 ≤ p) :
    ((calibrationPoly θ (calibratedPrevalence θ ρ h)
          (calibratedImportation θ ρ h p)).roots.filter (0 < ·)).card ≤ 1 ∧
      (2 ≤ ((calibrationPoly θ (calibratedPrevalence θ ρ h)
            (calibratedImportation θ ρ h p)).roots.filter (0 ≤ ·)).card →
        θ.α * θ.β * θ.f = 0 ∧ θ.γL = 0 ∧ calibratedImportation θ ρ h p = 0) ∧
      ∀ (lam₁ lam₂ δ₁ δ₂ : ℝ) (x₁ x₂ : State), 0 < lam₁ → 0 < lam₂ →
        IsCalibratedEquilibrium θ ρ h p lam₁ δ₁ x₁ →
          IsCalibratedEquilibrium θ ρ h p lam₂ δ₂ x₂ → lam₁ = lam₂

end WantedExt.Biology.Epidemiology.VivaxTransmissionCalibrationWanted
