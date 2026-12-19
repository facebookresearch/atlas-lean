/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Trade.FrechetFrontier
public import MathlibExt.Probability.Distributions.GammaLIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Filter Topology Set

namespace Domains.Economics.FrechetFrontier

/-- **A Fréchet frontier of knowledge stays Fréchet.** Let $\theta, \beta, \lambda_0$ be real
numbers with $\theta > 0$ and $\lambda_0 > 0$. For every real time $t$, let $F_t$ and $G_t$ be
probability measures concentrated on $(0, \infty)$: each has zero mass on $(-\infty, 0]$.
Write $F_t(q) = (F_t((-\infty, q])).\mathrm{toReal}$ and likewise for $G_t(q)$.
Suppose $F_t(q) > 0$ for every real $t$ and $q > 0$, and let $\alpha : \mathbb{R} \to
\mathbb{R}$ satisfy $\alpha_t > 0$ for every real $t$. The power-law arrival rate is
$A_t(z) = \alpha_t z^{-\theta}$ for $z > 0$.

Assume that $x \mapsto x^{\beta\theta}$ is integrable on $(0, \infty)$ with respect to $G_t$
for every real $t$, that the logarithmic frontier evolves according to
$$
\left.\frac{d}{ds}\log F_s(q)\right|_{s=t}
= -\int_0^\infty \alpha_t (q/x^\beta)^{-\theta}\,dG_t(x)
\qquad (t \in \mathbb{R},\ q > 0),
$$
and that $\lim_{q\to\infty} q^{\beta\theta}[1-G_t(q)] = 0$ for every real $t$.
Assume also $F_0(q) = \exp(-\lambda_0 q^{-\theta})$ for every $q > 0$.

Define the real stock of knowledge by
$$
\lambda_t = L(t) = \lambda_0 + \int_0^t \alpha_\tau
  \left(\int_0^\infty x^{\beta\theta}\,dG_\tau(x)\right)\,d\tau,
$$
using Bochner integrals and the oriented Lebesgue time integral from $0$ to $t$.
Then $L(0) = \lambda_0$, and for every $t \ge 0$ the stock is positive and satisfies
$$
\dot L(t) = \alpha_t \int_0^\infty x^{\beta\theta}\,dG_t(x).
$$
For every $t \ge 0$ and $q > 0$, $F_t(q) = \exp(-L(t)q^{-\theta})$.
If $0 \le \beta < 1$ and $G_t = F_t$ as measures for every $t \ge 0$, then for every $t \ge 0$
the stock also satisfies $\dot L(t) = \alpha_t\Gamma(1-\beta)L(t)^\beta$.

Prerequisites:
* [The frontier convergence theorem][frontier]: `hasDerivAt_log_frontier_and_tendsto`.
* [Change of variables][change]: `MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`.
* [Euler's gamma integral][gamma]: `ProbabilityTheory.lintegral_rpow_mul_exp_neg_mul_Ioi`.

[frontier]: https://github.com/facebookresearch/atlas-lean/blob/b0456edc809f225a8ec078449350a2d83d03dae5/Domains/Economics/Trade/FrechetFrontier.lean
[change]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/JacobianOneDim.html#MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
[gamma]: https://github.com/facebookresearch/atlas-lean/blob/b0456edc809f225a8ec078449350a2d83d03dae5/MathlibExt/Probability/Distributions/GammaLIntegral.lean

Source: F. J. Buera and E. Oberfield, "The global diffusion of ideas", Econometrica
88(1):83–114 (2020), Section 2, Assumptions 2–3 and equation (4),
https://doi.org/10.3982/ECTA14044. -/
theorem_wanted frontier_stays_frechet {θ β : ℝ} (hθ : 0 < θ)
    {F G : ℝ → Measure ℝ} {α : ℝ → ℝ} (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (hF : ∀ t, IsProbabilityMeasure (F t)) (hF0 : ∀ t, F t (Iic 0) = 0)
    (hpos : ∀ t q, 0 < q → 0 < (F t (Iic q)).toReal)
    (hG : ∀ t, IsProbabilityMeasure (G t) ∧ G t (Iic 0) = 0)
    (hα : ∀ t, 0 < α t)
    (hmoment : ∀ t, IntegrableOn (fun x : ℝ => x ^ (β * θ)) (Ioi 0) (G t))
    (hevol : ∀ t q, 0 < q → HasDerivAt (fun s => Real.log (F s (Iic q)).toReal)
      (-∫ q' in Ioi 0, α t * (q / q' ^ β) ^ (-θ) ∂(G t)) t)
    (htail : ∀ t, Tendsto (fun q => q ^ (β * θ) * (1 - (G t (Iic q)).toReal))
      atTop (𝓝 0))
    (hinit : ∀ q, 0 < q → (F 0 (Iic q)).toReal = Real.exp (-lambda0 * q ^ (-θ))) :
    let L : ℝ → ℝ := fun t =>
      lambda0 + ∫ τ in (0 : ℝ)..t, α τ * ∫ x in Ioi 0, x ^ (β * θ) ∂(G τ)
    L 0 = lambda0 ∧
      (∀ t, 0 ≤ t → 0 < L t) ∧
      (∀ t, 0 ≤ t → HasDerivAt L (α t * ∫ x in Ioi 0, x ^ (β * θ) ∂(G t)) t) ∧
      (∀ t q, 0 ≤ t → 0 < q → (F t (Iic q)).toReal = Real.exp (-L t * q ^ (-θ))) ∧
      (0 ≤ β → β < 1 → (∀ t, 0 ≤ t → G t = F t) →
        ∀ t, 0 ≤ t → HasDerivAt L (α t * Real.Gamma (1 - β) * L t ^ β) t)

end Domains.Economics.FrechetFrontier
