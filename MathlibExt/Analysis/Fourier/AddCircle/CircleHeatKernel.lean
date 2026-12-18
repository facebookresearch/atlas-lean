/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircle

import MathlibExt.NumberTheory.QuadraticForms.BinaryTheta

/-!
# Heat kernel on the circle

For a time $t$ and a point $\theta$ of the circle $\mathbb{R}/2\pi\mathbb{Z}$, the heat kernel on
the circle is $H_t(\theta) = \sum_{j \in \mathbb{Z}} e^{-tj^2} e^{ij\theta}$, the sum of the
separated solutions $e^{-tj^2} e^{ij\theta}$ of the circle's heat equation with diffusivity one.
The circle is `MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted.T`, that is
`AddCircle (2 * π)`, and $e^{ij\theta}$ is Mathlib's character `fourier j θ` on it.

## Main definitions

* `circleHeatKernel`: the heat kernel $H_t$ on the circle.

## Main statements

* `summable_circleHeatKernel`: for $t > 0$ the series of $H_t(\theta)$ converges absolutely.
* `circleHeatKernel_coe`: at a real angle $\theta$, $H_t(\theta) = \sum_j e^{-tj^2} e^{ij\theta}$.
* `periodic_circleHeatKernel`: as a function of a real angle, $H_t$ is $2\pi$-periodic.

## Implementation notes

The definition takes every real $t$, while the source works with $t > 0$ and an angle
$-\pi \le \theta < \pi$. The sum is Mathlib's `tsum`, so for $t \le 0$, where the terms do not
tend to $0$, the definition gives $0$. The angle lives in `AddCircle (2 * π)`, so $H_t$ is a
function on the circle, and its $2\pi$-periodicity as a function of a real angle holds by
construction.

The kernel is Mathlib's Jacobi theta function after a change of variables: at a real angle
$\theta$ and for every real $t$, $H_t(\theta)$ equals `jacobiTheta₂ (θ / (2 * π)) (I * t / π)`,
term by term, as the test module proves; Mathlib's `summable_jacobiTheta₂_term_iff` gives the
summability of the same terms exactly when $t > 0$. The definition keeps the page's form.

## References

* [J. Kinnunen, *Partial Differential Equations* (§2.12, pp. 47–51)][kinnunen2025pde]
-/

@[expose] public section

open Complex Real
open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)

namespace MathlibExt.Analysis.Fourier

/-- **Heat kernel on the circle.** For a real number $t$ and a point $\theta$ of the circle
$\mathbb{R}/2\pi\mathbb{Z}$, the heat kernel on the circle is

$$H_t(\theta) = \sum_{j \in \mathbb{Z}} e^{-tj^2} e^{ij\theta},$$

where the sum is read as $0$ when the series does not converge, which happens exactly when
$t \le 0$.

Source: introduced here, for the heat kernel of [J. Kinnunen, *Partial Differential Equations*
(§2.12, p. 51)][kinnunen2025pde], which is defined there for $t > 0$ and $-\pi \le \theta < \pi$. -/
noncomputable def circleHeatKernel (t : ℝ) (θ : T) : ℂ :=
  ∑' j : ℤ, (Real.exp (-t * (j : ℝ) ^ 2) : ℂ) * fourier j θ

/-- **Absolute convergence of the heat kernel series on the circle.** For $t > 0$ and every point
$\theta$ of the circle $\mathbb{R}/2\pi\mathbb{Z}$, the series
$\sum_{j \in \mathbb{Z}} e^{-tj^2} e^{ij\theta}$ that defines $H_t(\theta)$ converges absolutely.

Source: [J. Kinnunen, *Partial Differential Equations* (§2.12, p. 51)][kinnunen2025pde], which
bounds the partial sums of this series by $\sum_{j \in \mathbb{Z}} e^{-j^2 t}$, finite for
$t > 0$. -/
theorem summable_circleHeatKernel {t : ℝ} (ht : 0 < t) (θ : T) :
    Summable fun j : ℤ => ‖(Real.exp (-t * (j : ℝ) ^ 2) : ℂ) * fourier j θ‖ := by
  refine (MetaMathlibExt.summable_exp_neg_mul_sq ht).congr fun j => ?_
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- **The heat kernel on the circle at a real angle.** For a real number $t$ and a real angle
$\theta$, read on the circle $\mathbb{R}/2\pi\mathbb{Z}$,

$$H_t(\theta) = \sum_{j \in \mathbb{Z}} e^{-tj^2} e^{ij\theta},$$

where, on both sides, the sum is read as $0$ when the series does not converge, that is, when
$t \le 0$.

Source: [J. Kinnunen, *Partial Differential Equations* (§2.12, p. 51)][kinnunen2025pde], which
defines the heat kernel by this series for $t > 0$ and $-\pi \le \theta < \pi$. -/
theorem circleHeatKernel_coe (t θ : ℝ) :
    circleHeatKernel t (θ : T) =
      ∑' j : ℤ, (Real.exp (-t * (j : ℝ) ^ 2) : ℂ) * cexp (j * θ * I) := by
  unfold circleHeatKernel
  congr 1
  funext j
  rw [fourier_coe_apply]
  congr 2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  push_cast
  field_simp

/-- **Periodicity of the heat kernel on the circle.** For a real number $t$, the function
$\theta \mapsto H_t(\theta)$ of a real angle $\theta$, read on the circle
$\mathbb{R}/2\pi\mathbb{Z}$, is $2\pi$-periodic.

Source: derived here: each term $e^{-tj^2} e^{ij\theta}$ of the series is $2\pi$-periodic in
$\theta$. -/
theorem periodic_circleHeatKernel (t : ℝ) :
    Function.Periodic (fun θ : ℝ => circleHeatKernel t (θ : T)) (2 * π) := fun θ => by
  simp only [AddCircle.coe_add_period]

end MathlibExt.Analysis.Fourier
