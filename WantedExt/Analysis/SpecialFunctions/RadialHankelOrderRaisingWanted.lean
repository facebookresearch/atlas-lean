/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Raising the order of a radial Hankel transform

The radial Hankel transform of order `ν` is normalized so that, for `ν = n / 2 - 1`, it is the
radial kernel of a function of the Laplacian on `ℝⁿ`. Its order `-1/2` is a cosine integral, and
raising the order by one is a radial derivative.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§7.5)][teschl2014mathematical]
-/

@[expose] public section

open MeasureTheory Set Real

namespace MetaMathlibExt.RadialHankel

/-- **Radial Hankel transform.** For a real order `ν`, a function `f : ℝ → ℂ` and `r : ℝ`,
$$T_\nu f(r) = (2\pi)^{-(\nu+1)} \int_0^\infty f(s)\,(s/r)^\nu J_\nu(rs)\,s\,ds,$$
with `J_ν` the Bessel function of the first kind `MetaMathlibExt.besselJ`, the integral a Bochner
integral over `(0, ∞)` for Lebesgue measure, and `(s/r)^ν` the real power. The transform is used
only at `r > 0`, where every factor is the classical one; elsewhere, and for non-integrable
integrands, Lean's conventions (`0` for a non-integrable integral) apply.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (Theorem 7.22, (7.61)–(7.62),
p. 203, and Problem 7.14, p. 205)][teschl2014mathematical]: the kernel
$F(r) = (2\pi)^{-n/2} H_{n/2-1}(f(s^2)(s/r)^{n/2-1})(r)$ of Theorem 7.22, with
$H_\nu(g)(r) = \int_0^\infty g(s) J_\nu(sr)\,s\,ds$ for $\nu \ge -1/2$; at $\nu = n/2 - 1$ the
prefactor is $(2\pi)^{-(\nu+1)}$. Problem 7.14 prints this prefactor of its modified Hankel
transform as $(2\pi)^{-\nu+1}$, which does not give its own order `-1/2` identity; the prefactor
here is Theorem 7.22's, as on the planned page. -/
noncomputable def transform (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (((2 * π) ^ (-(ν + 1)) : ℝ) : ℂ) *
    ∫ s in Ioi (0 : ℝ), f s * (((s / r) ^ ν : ℝ) : ℂ) * besselJ ν ((r * s : ℝ) : ℂ) * (s : ℂ)

/-- **Order raising for the radial Hankel transform.** Let `f : ℝ → ℂ` be integrable with
support in a compact interval `[a, b]` with `0 < a`. Then:

* at order `-1/2`, for every `r > 0`,
  $$T_{-1/2} f(r) = \frac{1}{\pi} \int_0^\infty f(s) \cos(rs)\,ds;$$
* for every order `ν ≥ -1/2` and every `r > 0`, `T_ν f` is differentiable at `r` with derivative
  `-2πr · T_{ν+1} f(r)`; that is, $T_{\nu+1} f(r) = -\frac{1}{2\pi r}\frac{d}{dr} T_\nu f(r)$.

The integrability and compact-support hypotheses are the planned page's sufficient hypothesis;
the source asks for the identities "under suitable assumptions on `f`".

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§7.5, Problem 7.14, p. 205,
with the normalization of Theorem 7.22, p. 203, and the Bessel series of Problem 7.13,
p. 204)][teschl2014mathematical]. -/
theorem_wanted transform_neg_half_and_order_raising {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hf : Integrable f) (hsupp : Function.support f ⊆ Icc a b) :
    (∀ r : ℝ, 0 < r →
      transform (-1 / 2) f r =
        ((1 / π : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), f s * (Real.cos (r * s) : ℂ)) ∧
    ∀ ν : ℝ, -1 / 2 ≤ ν → ∀ r : ℝ, 0 < r →
      HasDerivAt (transform ν f) (-((2 * π * r : ℝ) : ℂ) * transform (ν + 1) f r) r

end MetaMathlibExt.RadialHankel
