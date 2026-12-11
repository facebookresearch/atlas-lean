/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian solutions of a nonlocal logistic population equation -/

@[expose] public section

namespace WantedExt.Biology.GaussianPhenotypeLogisticWanted

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Let $D, \gamma, \kappa, \rho_0, \sigma_0 > 0$ and $\varphi, m_0 \in \mathbb R$. On
$t \ge 0$, $y \in \mathbb R$, the phenotype equation

$$
\partial_t n = D\,\partial_y^2 n + n\bigl(\gamma-(y-\varphi)^2-\kappa\rho(t)\bigr),
\qquad \rho(t)=\int_{\mathbb R} n(t,y)\,dy,
$$

has a nonnegative solution with integrable, twice continuously differentiable trait slices and
initial density $n(0,y)=\rho_0\,g_{m_0,\sigma_0^2}(y)$, where $g_{m,s}$ is the normal density
with mean $m$ and variance $s$. At all $t \ge 0$ this solution has
$n(t,y)=\rho(t)\,g_{m(t),1/v(t)}(y)$ and $v(t)>0$. The inverse variance $v$, mean $m$, and mass
$\rho$ have initial values $1/\sigma_0^2$, $m_0$, and $\rho_0$, and obey

$$
v'=2(1-Dv^2),\qquad m'=\frac{2}{v}(\varphi-m),\qquad
\rho'=\bigl(\gamma-1/v-(m-\varphi)^2-\kappa\rho\bigr)\rho.
$$

Time derivatives at zero are right derivatives. As $t\to\infty$, $v\to 1/\sqrt{D}$ and
$m\to\varphi$; if $\gamma>\sqrt{D}$, then $\rho\to(\gamma-\sqrt{D})/\kappa$. The finite-time
equations do not require the sign assumption on $\gamma$, and the mass limit has its own stronger
hypothesis, so positivity of $\gamma$ is retained only to match the stated model.

Source: A. Ardaševa et al., *Evolutionary dynamics of competing phenotype-structured populations
in periodically fluctuating environments*, J. Math. Biol. 80 (2020), 775–807,
<https://doi.org/10.1007/s00285-019-01441-5>, Proposition 1 (Gaussian reduction for competing
populations), as reported for the single-population model by T. Lorenzi, K. J. Painter and C. Villa,
*Phenotype structuring in collective cell migration: a tutorial of mathematical models and methods*,
J. Math. Biol. 90 (2025), article 61, <https://doi.org/10.1007/s00285-025-02223-y>, Eqs. (10)–(12)
and §4.2.2, Eqs. (31)–(33). The source does not prove the three fixed-$D$ time limits as stated here. -/
theorem_wanted exists_gaussian_solution (D γ κ φ ρ₀ σ₀ m₀ : ℝ)
    (hD : 0 < D) (_hγ : 0 < γ) (hκ : 0 < κ) (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    ∃ (n : ℝ → ℝ → ℝ) (v m ρ : ℝ → ℝ),
      (∀ y, n 0 y = ρ₀ * gaussianPDFReal m₀ (Real.toNNReal (σ₀ ^ 2)) y) ∧
      v 0 = 1 / σ₀ ^ 2 ∧ m 0 = m₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        0 < v t ∧ Integrable (n t) ∧ ContDiff ℝ 2 (n t) ∧ ρ t = ∫ y, n t y) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ y : ℝ,
        0 ≤ n t y ∧ n t y = ρ t * gaussianPDFReal (m t) (Real.toNNReal (1 / v t)) y ∧
        HasDerivWithinAt (fun s ↦ n s y)
          (D * iteratedDeriv 2 (n t) y + n t y * (γ - (y - φ) ^ 2 - κ * ρ t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt v (2 * (1 - D * (v t) ^ 2)) (Ici 0) t ∧
        HasDerivWithinAt m (2 / v t * (φ - m t)) (Ici 0) t ∧
        HasDerivWithinAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) (Ici 0) t) ∧
      Tendsto v atTop (𝓝 (1 / Real.sqrt D)) ∧ Tendsto m atTop (𝓝 φ) ∧
      (Real.sqrt D < γ → Tendsto ρ atTop (𝓝 ((γ - Real.sqrt D) / κ)))

end WantedExt.Biology.GaussianPhenotypeLogisticWanted
