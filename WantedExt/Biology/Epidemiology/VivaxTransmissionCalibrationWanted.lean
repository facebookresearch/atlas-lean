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

$$0 < h < \frac{\rho r}{1 - \alpha},$$

which forces $\rho > 0$. Let $I^* = h(1 - \alpha)/(\rho r)$, which lies in $(0, 1)$, and
$\delta = ph/(\rho(1 - I^*)) \ge 0$. Let $P$ be the cubic of the source's Eq. (17)
(`calibrationPoly`) built from $I^*$ and $\delta$: with $\Lambda = \lambda I^* + \delta$,

$$P(\lambda) = (\Lambda + \gamma_L + (1 - \alpha(1 - \beta)) f)(\Lambda + \gamma_L + r)
  \Bigl(\Lambda (1 - I^*) - \frac{r I^*}{1 - \alpha}\Bigr)
  + f\alpha(1 - \beta)\Lambda(1 - I^*)(\Lambda + \gamma_L + r) + f r I^* (\Lambda + r),$$

a polynomial of degree $3$ in $\lambda$ with leading coefficient $I^{*3}(1 - I^*) > 0$. Then:

1. $P$ has at most one positive real root, counting multiplicity;
2. if $P$ has at least two nonnegative real roots, counting multiplicity, then
   $\alpha\beta f = 0$, $\gamma_L = 0$ and $\delta = 0$;
3. the transmission rate consistent with the observations is unique: let, for $i = 1, 2$,
   $x_i = (I_L, I_0, S_L, S_0)$ be a state whose proportions sum to $1$, at which the right-hand
   sides of the model's Eqs. (1)–(4) with transmission rate $\lambda_i$ and importation rate
   $\delta_i$ vanish, whose observed incidence $\rho[(\lambda_i I + \delta_i)(1 - I) + f S_L]$ is
   $h$, and with $ph = \rho\delta_i(1 - I)$, where $I = I_L + I_0$ (`IsCalibratedEquilibrium`).
   If $\lambda_1, \lambda_2 \ge 0$ and the four proportions of both states are nonnegative,
   then $\lambda_1 = \lambda_2$; if $\lambda_1, \lambda_2 > 0$, then $\lambda_1 = \lambda_2$
   whatever the signs of the proportions.

Clause 3 follows from clauses 1 and 2 (`IsCalibratedEquilibrium.lam_eq_of_nonneg` and
`IsCalibratedEquilibrium.lam_eq_of_pos`). The statement does not assume $\beta \le 1$,
$\rho \le 1$ or $p \le 1$; the source does not cover $\beta > 1$, $\rho > 1$ or $p > 1$.

Source: C. Champagne et al., Math. Biosci. 343 (2022) 108750, Theorem 1 with its proof in
Appendix A, and Sections 3.1 and 3.2. The source states Theorem 1 under $h > 0$, $r > 0$ and
$\alpha < 1$, without $h < \rho r/(1 - \alpha)$, which its Section 3.2 adds, and states clause 2
with $\alpha\beta = \gamma_L = \delta = 0$ in place of $\alpha\beta f = \gamma_L = \delta = 0$; it
does not say whether roots are counted with multiplicity. The source does not prove clause 3 in
the form stated here: its Section 3.1 shows that the transmission rate of every such equilibrium
is a root of $P$, and after Theorem 1 it calls the nonnegative solution unique except when
$\alpha\beta = \gamma_L = \delta = 0$. -/
theorem_wanted transmissionRate_unique (θ : Params) {ρ h p : ℝ} (hr : 0 < θ.r) (hα0 : 0 ≤ θ.α)
    (hα1 : θ.α < 1) (hβ : 0 ≤ θ.β) (hγ : 0 ≤ θ.γL) (hf : 0 ≤ θ.f) (hh : 0 < h)
    (hhρ : h < ρ * θ.r / (1 - θ.α)) (hp : 0 ≤ p) :
    ((calibrationPoly θ (calibratedPrevalence θ ρ h)
          (calibratedImportation θ ρ h p)).roots.filter (0 < ·)).card ≤ 1 ∧
      (2 ≤ ((calibrationPoly θ (calibratedPrevalence θ ρ h)
            (calibratedImportation θ ρ h p)).roots.filter (0 ≤ ·)).card →
        θ.α * θ.β * θ.f = 0 ∧ θ.γL = 0 ∧ calibratedImportation θ ρ h p = 0) ∧
      ∀ (lam₁ lam₂ δ₁ δ₂ : ℝ) (x₁ x₂ : State), IsCalibratedEquilibrium θ ρ h p lam₁ δ₁ x₁ →
        IsCalibratedEquilibrium θ ρ h p lam₂ δ₂ x₂ →
          (0 ≤ lam₁ → 0 ≤ lam₂ → x₁.Nonneg → x₂.Nonneg → lam₁ = lam₂) ∧
            (0 < lam₁ → 0 < lam₂ → lam₁ = lam₂)

end WantedExt.Biology.Epidemiology.VivaxTransmissionCalibrationWanted
