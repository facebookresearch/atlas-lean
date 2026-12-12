/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CaputoFabrizioSIS
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Equilibria of the Caputo–Fabrizio SIS model with mixed fractional order

In the SIS model of Balzotti, D'Ovidio, Lai and Loreti only the susceptible class evolves with
the Caputo–Fabrizio derivative of order `α`:

  `ᶜᶠDᵅ S = -F(S, I) I`,   `I' = F(S, I) I`,   `F(S, I) = β S / (S + I) - γ`,

with `β, γ > 0`, `S₀, I₀ ≥ 0`, `S₀ + I₀ > 0`, `γ < α / (1 - α)` and `M = M(α) ≥ α`. The model,
its solutions and the quantities below are those of
`Domains.Biology.Epidemiology.CaputoFabrizioSIS`; solutions are absolutely continuous on every
`[0, T]`, the fractional equation holds at every `t ≥ 0` (`t = 0` included, where it forces
`F(S₀, I₀) I₀ = 0`), and the other differential equations hold almost everywhere.

The statements below are the source's Theorem 2 and Propositions 1 and 2 as the page restates
them (the first two items), with two further corrections made here (the last two items):

* **Reduction.** Differentiating the fractional equation gives the first-order system
  `M S' = -(1 - α) (F I)' - α F I`, `I' = F I`, along which
  `P = M S + α I + (1 - α) (β - γ - β I / (S + I)) I` is conserved. The source states the
  reduction `S = g(I)`, `I' = (β - γ - β I / (g(I) + I)) I` for the fractional system itself;
  a solution of the first-order system satisfies `ᶜᶠDᵅ S + F I = F(S₀, I₀) I₀ e^{-α t / (1 - α)}`
  instead, so it solves the fractional system only when `F(S₀, I₀) I₀ = 0`. The reduction and the
  later statements are about the first-order system.
* **Equilibria and limits.** The page adds `I₀ > 0` in the endemic case (for `I₀ = 0` the
  solution has `I ≡ 0`), and the susceptible limit for `β / γ ≤ 1` is `P_α / M`, not the source's
  `P_α`.
* **Monotonicity of the total population** (correction made here). For `β / γ > 1` and
  `0 < I₀ < E_α` the source and the page claim that `N = S + I` increases strictly. It converges to
  `N_α` and increases strictly from some time on, but it increases strictly on all of `[0, ∞)`
  only when `(M - α) + (1 - α) (γ + β (I₀ - S₀) / (S₀ + I₀)) ≥ 0`: otherwise `N` decreases at
  first. The test module gives parameters satisfying the assumptions, with `I₀ < E_α`, for which
  this quantity is negative.
* **Recovering the order** (correction made here). The formula for `α` in terms of the limit
  `N_∞` of `N` fails when `(S₀, I₀)` is the endemic equilibrium, `I₀ = E_α`: then `N` is constant,
  `N_∞ = N₀` for every order, and the formula's denominator vanishes. The statement excludes
  `I₀ = E_α`. It uses `β² I₀ S₀` as the first term of the denominator, which solving the limit
  equation gives; both versions of the source print `β I₀ S₀`.

Source: C. Balzotti, M. D'Ovidio, A. C. Lai and P. Loreti, *Effects of fractional derivatives with
different orders in SIS epidemic models*, Computation 9 (2021), 89,
doi:10.3390/computation9080089; preprint arXiv:2107.02877, Section 3.1: Theorem 2,
Proposition 1, Proposition 2 and the formula for `α` after it.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CaputoFabrizioSISWanted

open Domains.Biology.Epidemiology.CaputoFabrizioSIS
open Filter Set Topology

/-- **Conservation law.** Let $\alpha < 1$, $\beta, \gamma > 0$, $S_0, I_0 \ge 0$ with
$S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is the value $M(\alpha)$
of the scaling factor. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$. Let
$(S, I)$ be a pair of functions, nonnegative on $[0, \infty)$, that solves the first-order system
$M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
$I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$, by
Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$. Then, for every $t \ge 0$,

$$
M S(t) + \alpha I(t) + (1-\alpha)\Big(\beta - \gamma - \frac{\beta I(t)}{S(t)+I(t)}\Big) I(t)
= P_\alpha,
$$

with Lean's convention $x/0 = 0$ for the quotient where $S(t) + I(t) = 0$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Theorem 2 and equation (19) in
its proof. -/
theorem_wanted conservedQuantity_eq_of_isFirstOrderSolution {M α β γ S₀ I₀ : ℝ}
    (h : Assumptions M α β γ S₀ I₀) {S I : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hsol : IsFirstOrderSolution M α β γ S₀ I₀ S I) (t : ℝ)
    (ht : 0 ≤ t) :
    conservedQuantity M α β γ (S t) (I t) = conservedQuantity M α β γ S₀ I₀

/-- **Nonnegative solutions of the conservation law.** Let $\alpha < 1$, $\beta, \gamma > 0$,
$S_0, I_0 \ge 0$ with $S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$
is the value $M(\alpha)$ of the scaling factor. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$. Let
$B = (\alpha + M + (1-\alpha)(\beta-\gamma))/2$, $C = M(\alpha - (1-\alpha)\gamma)$ and

$$
g_\alpha(x) = \frac{1}{M}\Big(-B x + \frac{P_\alpha}{2}
+ \sqrt{\big(B x - \tfrac{P_\alpha}{2}\big)^2 - C x^2 + M P_\alpha x}\Big),
$$

where $\sqrt{y}$ is taken to be $0$ for $y < 0$. For all $x \ge 0$ and $s \ge 0$ with $s + x > 0$,

$$
M s + \alpha x + (1-\alpha)\Big(\beta - \gamma - \frac{\beta x}{s + x}\Big) x = P_\alpha
\iff s = g_\alpha(x).
$$

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Theorem 2 and its proof
(solving (19) for $S(t)$ "and selecting the only possibly non-negative solution"). -/
theorem_wanted conservedQuantity_eq_iff {M α β γ S₀ I₀ : ℝ} (h : Assumptions M α β γ S₀ I₀)
    {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hsx : 0 < s + x) :
    conservedQuantity M α β γ s x = conservedQuantity M α β γ S₀ I₀ ↔
      s = susceptibleOfInfected M α β γ (conservedQuantity M α β γ S₀ I₀) x

/-- **Convexity of $g_\alpha$.** Let $\alpha < 1$, $\beta, \gamma > 0$, $S_0, I_0 \ge 0$ with
$S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is the value $M(\alpha)$
of the scaling factor. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$. Let
$B = (\alpha + M + (1-\alpha)(\beta-\gamma))/2$, $C = M(\alpha - (1-\alpha)\gamma)$ and

$$
g_\alpha(x) = \frac{1}{M}\Big(-B x + \frac{P_\alpha}{2}
+ \sqrt{\big(B x - \tfrac{P_\alpha}{2}\big)^2 - C x^2 + M P_\alpha x}\Big),
$$

where $\sqrt{y}$ is taken to be $0$ for $y < 0$. Then $g_\alpha$ is convex on $\mathbb{R}$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, proof of Proposition 2,
equation (20). -/
theorem_wanted convexOn_susceptibleOfInfected {M α β γ S₀ I₀ : ℝ}
    (h : Assumptions M α β γ S₀ I₀) :
    ConvexOn ℝ univ (susceptibleOfInfected M α β γ (conservedQuantity M α β γ S₀ I₀))

/-- **Reduction to one equation.** Let $\alpha < 1$, $\beta, \gamma > 0$, $S_0, I_0 \ge 0$ with
$S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is the value $M(\alpha)$
of the scaling factor. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$. Let
$B = (\alpha + M + (1-\alpha)(\beta-\gamma))/2$, $C = M(\alpha - (1-\alpha)\gamma)$ and

$$
g_\alpha(x) = \frac{1}{M}\Big(-B x + \frac{P_\alpha}{2}
+ \sqrt{\big(B x - \tfrac{P_\alpha}{2}\big)^2 - C x^2 + M P_\alpha x}\Big),
$$

where $\sqrt{y}$ is taken to be $0$ for $y < 0$. For functions $S, I$ that are nonnegative on
$[0, \infty)$, the following are equivalent:

* $(S, I)$ solves the first-order system
  $M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
  $I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$,
  by Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every
  $[0, T]$ and the equations hold at almost every $t \ge 0$;
* $S(t) = g_\alpha(I(t))$ for every $t \ge 0$, and $I$ solves
  $I' = \big(\beta - \gamma - \beta I/(g_\alpha(I) + I)\big) I$, $I(0) = I_0$ (with the quotient
  $0$ where $g_\alpha(I) + I = 0$): $I$ is absolutely continuous on every $[0, T]$ and the equation
  holds at almost every $t \ge 0$.

The source states this equivalence for the Caputo–Fabrizio system itself; here it is stated for the
first-order system (18) of its proof.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Theorem 2. -/
theorem_wanted isFirstOrderSolution_iff {M α β γ S₀ I₀ : ℝ} (h : Assumptions M α β γ S₀ I₀)
    {S I : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) :
    IsFirstOrderSolution M α β γ S₀ I₀ S I ↔
      (∀ t, 0 ≤ t →
        S t = susceptibleOfInfected M α β γ (conservedQuantity M α β γ S₀ I₀) (I t)) ∧
        IsReducedSolution M α β γ (conservedQuantity M α β γ S₀ I₀) I₀ I

/-- **The first-order system and the Caputo–Fabrizio system.** Let $\alpha < 1$,
$\beta, \gamma > 0$, $S_0, I_0 \ge 0$ with $S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and
$M \ge \alpha$, where $M$ is the value $M(\alpha)$ of the scaling factor. Let $(S, I)$ solve the
first-order system $M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$,
$S(0) = S_0$, $I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where
$S + I = 0$, by Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on
every $[0, T]$ and the equations hold at almost every $t \ge 0$. Let

$$
{}^{\mathrm{CF}}D_t^{\alpha} S(t)
= \frac{M}{1-\alpha}\int_0^t S'(\tau)\, e^{-\alpha(t-\tau)/(1-\alpha)}\,d\tau
$$

be the Caputo–Fabrizio derivative, where $S'$ is taken to be $0$ where $S$ is not differentiable.
Then

$$
{}^{\mathrm{CF}}D_t^{\alpha} S(t) + F(S(t), I(t))\,I(t) = F(S_0, I_0)\,I_0\,e^{-\alpha t/(1-\alpha)}
\qquad \text{for every } t \ge 0,
$$

and $(S, I)$ solves the Caputo–Fabrizio system ${}^{\mathrm{CF}}D_t^{\alpha} S = -F(S,I)\,I$ at
every $t \ge 0$, $I' = F(S,I)\,I$ at almost every $t \ge 0$, $S(0) = S_0$, $I(0) = I_0$, with $S$
and $I$ absolutely continuous on every $[0, T]$, if and only if $F(S_0, I_0)\,I_0 = 0$.

Source: not stated in Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, whose Theorem 2
states the reduction for the Caputo–Fabrizio system itself and whose proof passes to the first-order
system (18) with the identity (13). -/
theorem_wanted caputoFabrizioDeriv_add_eq_and_iff {M α β γ S₀ I₀ : ℝ}
    (h : Assumptions M α β γ S₀ I₀) {S I : ℝ → ℝ}
    (hsol : IsFirstOrderSolution M α β γ S₀ I₀ S I) :
    (∀ t, 0 ≤ t → MetaMathlibExt.caputoFabrizioDeriv M α 0 S t + netRate β γ (S t) (I t) * I t =
        netRate β γ S₀ I₀ * I₀ * Real.exp (-(α * t / (1 - α)))) ∧
      (IsCaputoFabrizioSolution M α β γ S₀ I₀ S I ↔ netRate β γ S₀ I₀ * I₀ = 0)

/-- **Differentiating the fractional equation.** Let $\alpha < 1$, $\beta, \gamma > 0$,
$S_0, I_0 \ge 0$ with $S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is
the value $M(\alpha)$ of the scaling factor, and let $F(S,I) = \beta S/(S+I) - \gamma$ (and
$F(S,I) = -\gamma$ where $S + I = 0$, by Lean's convention $x/0 = 0$). Let $(S, I)$ solve the
Caputo–Fabrizio system ${}^{\mathrm{CF}}D_t^{\alpha} S = -F(S,I)\,I$ at every $t \ge 0$,
$I' = F(S,I)\,I$ at almost every $t \ge 0$, $S(0) = S_0$, $I(0) = I_0$, with $S$ and $I$
absolutely continuous on every $[0, T]$, where

$$
{}^{\mathrm{CF}}D_t^{\alpha} S(t)
= \frac{M}{1-\alpha}\int_0^t S'(\tau)\, e^{-\alpha(t-\tau)/(1-\alpha)}\,d\tau
$$

and $S'$ is taken to be $0$ where $S$ is not differentiable. Then $(S, I)$ solves the first-order
system $M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$,
$S(0) = S_0$, $I(0) = I_0$: $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, proof of Theorem 2, which
differentiates the first equation of (12) with the identity (13). -/
theorem_wanted isFirstOrderSolution_of_isCaputoFabrizioSolution {M α β γ S₀ I₀ : ℝ}
    (h : Assumptions M α β γ S₀ I₀) {S I : ℝ → ℝ}
    (hsol : IsCaputoFabrizioSolution M α β γ S₀ I₀ S I) :
    IsFirstOrderSolution M α β γ S₀ I₀ S I

/-- **Equilibria of the scalar equation.** Let $\alpha < 1$, $\beta, \gamma > 0$, $S_0, I_0 \ge 0$
with $S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is the value
$M(\alpha)$ of the scaling factor. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$. Let
$B = (\alpha + M + (1-\alpha)(\beta-\gamma))/2$, $C = M(\alpha - (1-\alpha)\gamma)$ and

$$
g_\alpha(x) = \frac{1}{M}\Big(-B x + \frac{P_\alpha}{2}
+ \sqrt{\big(B x - \tfrac{P_\alpha}{2}\big)^2 - C x^2 + M P_\alpha x}\Big),
$$

where $\sqrt{y}$ is taken to be $0$ for $y < 0$. A real number $x$ is a zero of
$f(x) = \big(\beta - \gamma - \beta x/(g_\alpha(x) + x)\big) x$ (with the quotient $0$ where
$g_\alpha(x) + x = 0$) if and only if $x = 0$ or

$$
x = E_\alpha = \frac{(\beta-\gamma) P_\alpha}{\alpha(\beta-\gamma) + M\gamma}.
$$

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 1. -/
theorem_wanted reducedField_eq_zero_iff {M α β γ S₀ I₀ : ℝ} (h : Assumptions M α β γ S₀ I₀)
    (x : ℝ) :
    reducedField M α β γ (conservedQuantity M α β γ S₀ I₀) x = 0 ↔
      x = 0 ∨ x = endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀)

/-- **Global stability of the endemic equilibrium.** Let $\alpha < 1$, $\beta, \gamma > 0$,
$S_0, I_0 \ge 0$ with $S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is
the value $M(\alpha)$ of the scaling factor. Assume $I_0 > 0$ and $R = \beta/\gamma > 1$. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$ and
$E_\alpha = (\beta-\gamma) P_\alpha/(\alpha(\beta-\gamma) + M\gamma)$. Let $(S, I)$ be a pair of
functions, nonnegative on $[0, \infty)$, that solves the first-order system
$M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
$I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$, by
Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$. Then, as $t \to \infty$, $I(t) \to E_\alpha$ and
$S(t) \to \frac{\gamma}{\beta-\gamma} E_\alpha$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 1, for the
first-order system (18) and with $I_0 > 0$ added. -/
theorem_wanted tendsto_of_one_lt {M α β γ S₀ I₀ : ℝ} (h : Assumptions M α β γ S₀ I₀)
    (hI₀ : 0 < I₀) (hR : 1 < β / γ) {S I : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hsol : IsFirstOrderSolution M α β γ S₀ I₀ S I) :
    Tendsto I atTop (𝓝 (endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀))) ∧
      Tendsto S atTop
        (𝓝 (γ / (β - γ) * endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀)))

/-- **Global stability of the disease-free equilibrium.** Let $\alpha < 1$, $\beta, \gamma > 0$,
$S_0, I_0 \ge 0$ with $S_0 + I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is
the value $M(\alpha)$ of the scaling factor. Assume $R = \beta/\gamma \le 1$. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$. Let
$(S, I)$ be a pair of functions, nonnegative on $[0, \infty)$, that solves the first-order system
$M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
$I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$, by
Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$. Then, as $t \to \infty$, $I(t) \to 0$ and
$S(t) \to P_\alpha/M$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 1, for the
first-order system (18); the source prints the limit of $S$ as $P_\alpha$. -/
theorem_wanted tendsto_of_le_one {M α β γ S₀ I₀ : ℝ} (h : Assumptions M α β γ S₀ I₀)
    (hR : β / γ ≤ 1) {S I : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hsol : IsFirstOrderSolution M α β γ S₀ I₀ S I) :
    Tendsto I atTop (𝓝 0) ∧ Tendsto S atTop (𝓝 (conservedQuantity M α β γ S₀ I₀ / M))

/-- **No infection without initial infected.** Let $\alpha < 1$, $\beta, \gamma > 0$, $S_0 > 0$,
$I_0 = 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is the value $M(\alpha)$ of
the scaling factor. Let $(S, I)$ be a pair of functions, nonnegative on $[0, \infty)$, that solves
the first-order system $M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$,
$I' = F(S,I)\,I$, $S(0) = S_0$, $I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and
$F(S,I) = -\gamma$ where $S + I = 0$, by Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are
absolutely continuous on every $[0, T]$ and the equations hold at almost every $t \ge 0$. Then
$I(t) = 0$ for every $t \ge 0$.

Source: not stated in Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, whose Proposition
1 does not exclude $I_0 = 0$ in the endemic case; the proof of its Theorem 2 notes that $0$ is an
equilibrium of the scalar equation, whose vector field is locally Lipschitz. -/
theorem_wanted infected_eq_zero_of_infected_zero {M α β γ S₀ : ℝ}
    (h : Assumptions M α β γ S₀ 0) {S I : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hsol : IsFirstOrderSolution M α β γ S₀ 0 S I) (t : ℝ)
    (ht : 0 ≤ t) :
    I t = 0

/-- **Total population below the endemic level** (corrected form). Let $\alpha < 1$,
$\beta, \gamma > 0$, $S_0, I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is
the value $M(\alpha)$ of the scaling factor. Assume $R = \beta/\gamma > 1$. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$ and
$E_\alpha = (\beta-\gamma) P_\alpha/(\alpha(\beta-\gamma) + M\gamma)$, and assume $I_0 < E_\alpha$.
Let $(S, I)$ be a pair of functions, nonnegative on $[0, \infty)$, that solves the first-order
system $M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
$I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$, by
Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$. Then the total population $N = S + I$

* converges to $N_\alpha = \frac{\beta}{\beta-\gamma} E_\alpha$ as $t \to \infty$;
* is strictly increasing on $[t_0, \infty)$ for some $t_0 \ge 0$;
* is strictly increasing on $[0, \infty)$ if and only if
  $(M - \alpha) + (1-\alpha)\big(\gamma + \beta (I_0 - S_0)/(S_0 + I_0)\big) \ge 0$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 2, for the
first-order system (18), which states the limit. The source does not prove the second and third
clauses: it claims that $N$ is strictly increasing on $[0, \infty)$ without the condition of the
last clause, and its proof rests on the claim $1 + g_\alpha'(I_0) > 0$, which fails for some
admissible parameters. -/
theorem_wanted totalPopulation_of_lt_endemicLevel {M α β γ S₀ I₀ : ℝ}
    (h : Assumptions M α β γ S₀ I₀) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR : 1 < β / γ)
    (hE : I₀ < endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀)) {S I : ℝ → ℝ}
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hsol : IsFirstOrderSolution M α β γ S₀ I₀ S I) :
    Tendsto (fun t => S t + I t) atTop
        (𝓝 (β / (β - γ) * endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀))) ∧
      (∃ t₀, 0 ≤ t₀ ∧ StrictMonoOn (fun t => S t + I t) (Ici t₀)) ∧
      (StrictMonoOn (fun t => S t + I t) (Ici 0) ↔
        0 ≤ M - α + (1 - α) * (γ + β * (I₀ - S₀) / (S₀ + I₀)))

/-- **Total population above the endemic level, or below the threshold.** Let $\alpha < 1$,
$\beta, \gamma > 0$, $S_0, I_0 > 0$, $\gamma < \alpha/(1-\alpha)$ and $M \ge \alpha$, where $M$ is
the value $M(\alpha)$ of the scaling factor. Let $R = \beta/\gamma$. Let
$P_\alpha = M S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/(S_0+I_0)\big) I_0$ and
$E_\alpha = (\beta-\gamma) P_\alpha/(\alpha(\beta-\gamma) + M\gamma)$, and assume that $R > 1$ and
$I_0 > E_\alpha$, or that $R \le 1$. Let $(S, I)$ be a pair of functions, nonnegative on
$[0, \infty)$, that solves the first-order system
$M S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
$I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$, by
Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$. Then the total population $N = S + I$ is strictly
decreasing on $[0, \infty)$ and converges to a real limit as $t \to \infty$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Proposition 2, for the
first-order system (18). The source also names the limit, as $P_\alpha/M$; that is the limit for
$R \le 1$, but for $R > 1$ and $I_0 > E_\alpha$ the limit is $\frac{\beta}{\beta-\gamma} E_\alpha$,
which differs from $P_\alpha/M$ unless $M = \alpha$, so the statement here does not name it. -/
theorem_wanted strictAntiOn_totalPopulation {M α β γ S₀ I₀ : ℝ}
    (h : Assumptions M α β γ S₀ I₀) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    (hcase : (1 < β / γ ∧ endemicLevel M α β γ (conservedQuantity M α β γ S₀ I₀) < I₀) ∨
      β / γ ≤ 1)
    {S I : ℝ → ℝ} (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hsol : IsFirstOrderSolution M α β γ S₀ I₀ S I) :
    StrictAntiOn (fun t => S t + I t) (Ici 0) ∧
      ∃ L : ℝ, Tendsto (fun t => S t + I t) atTop (𝓝 L)

/-- **Recovering the fractional order** (corrected form). Let the value $M(\alpha)$ of the scaling
factor be $M = 1$, as when the scaling factor is identically $1$. Let $\alpha < 1$,
$\beta, \gamma > 0$, $S_0, I_0 > 0$ and $\gamma < \alpha/(1-\alpha)$, and assume
$R = \beta/\gamma > 1$. Let $N_0 = S_0 + I_0$,
$P_\alpha = S_0 + \alpha I_0 + (1-\alpha)\big(\beta - \gamma - \beta I_0/N_0\big) I_0$ and
$E_\alpha = (\beta-\gamma) P_\alpha/(\alpha(\beta-\gamma) + \gamma)$, and assume $I_0 \ne E_\alpha$.
Let $(S, I)$ be a pair of functions, nonnegative on $[0, \infty)$, that solves the first-order
system $S' = -(1-\alpha)\big(F(S,I)\,I\big)' - \alpha F(S,I)\,I$, $I' = F(S,I)\,I$, $S(0) = S_0$,
$I(0) = I_0$, with $F(S,I) = \beta S/(S+I) - \gamma$ (and $F(S,I) = -\gamma$ where $S + I = 0$, by
Lean's convention $x/0 = 0$): $S$, $I$ and $F(S,I)\,I$ are absolutely continuous on every $[0, T]$
and the equations hold at almost every $t \ge 0$. If $S(t) + I(t) \to N_\infty$ as $t \to \infty$,
then

$$
\alpha = 1 - \frac{(N_\infty - N_0) N_0 \beta}
{\beta^2 I_0 S_0 - \beta N_0 (I_0 + \gamma I_0 - N_\infty) - \gamma N_0 N_\infty},
$$

where the quotient is read with Lean's convention $x/0 = 0$, and $\alpha = 1$ if and only if
$N_\infty = N_0$; since $\alpha < 1$, the latter says $N_\infty \ne N_0$.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, the formula for $\alpha$ after
Proposition 2, with $M(\alpha) \equiv 1$; the source does not assume $I_0 \ne E_\alpha$, and both of
its versions print $\beta I_0 S_0$ in place of $\beta^2 I_0 S_0$. -/
theorem_wanted order_eq_of_tendsto {α β γ S₀ I₀ : ℝ} (h : Assumptions 1 α β γ S₀ I₀)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR : 1 < β / γ)
    (hE : I₀ ≠ endemicLevel 1 α β γ (conservedQuantity 1 α β γ S₀ I₀)) {S I : ℝ → ℝ}
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hsol : IsFirstOrderSolution 1 α β γ S₀ I₀ S I) {Ninf : ℝ}
    (hN : Tendsto (fun t => S t + I t) atTop (𝓝 Ninf)) :
    α = 1 - (Ninf - (S₀ + I₀)) * (S₀ + I₀) * β /
        (β ^ 2 * I₀ * S₀ - β * (S₀ + I₀) * (I₀ + γ * I₀ - Ninf) - γ * (S₀ + I₀) * Ninf) ∧
      (α = 1 ↔ Ninf = S₀ + I₀)

end WantedExt.Biology.Epidemiology.CaputoFabrizioSISWanted
