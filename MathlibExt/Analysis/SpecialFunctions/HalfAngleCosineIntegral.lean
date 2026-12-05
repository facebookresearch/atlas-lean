/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral

/-!
# The complex half-angle cosine integral

For `-1 < u.re`, the integral of the principal complex power `cos(x / 2) ^ u` on
`[0, π]` is the zero sine-exponent case of `integral_cos_half_cpow_mul_sin_half_cpow`
in `MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral`.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS **26** (2026), Article A19, pp. 1–24, Lemma 1, p. 4, first equality of (8).
  https://math.colgate.edu/~integers/aa19/aa19.pdf
-/

namespace MetaMathlibExt

/-- **Integral of a complex power of $\cos(x/2)$ over $[0, \pi]$.** For every complex number $u$
with $\operatorname{Re} u > -1$,
$$
\int_0^\pi \cos(x/2)^u \, dx = 2^{-u} \pi \binom{u}{u/2},
$$
where $\cos(x/2)^u$ is the principal complex power of the nonnegative real $\cos(x/2)$ and
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial coefficient
of complex arguments.

This is the first equality of equation (8) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
public theorem integral_cos_half_cpow (u : ℂ) (hu : -1 < u.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.cos (x / 2) : ℂ)) ^ u =
      (2 : ℂ) ^ (-u) * Real.pi * gammaBinom u (u / 2) := by
  have hΓ : Complex.Gamma (u / 2 + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith)
  have hdiag : gammaBinom (u / 2) (u / 2) = 1 := by
    simp [gammaBinom, Complex.Gamma_one, hΓ]
  have hzero : gammaBinom 0 0 = 1 := by simp [gammaBinom, Complex.Gamma_one]
  simpa only [Complex.cpow_zero, mul_one, sub_zero, zero_div, hzero, add_zero, hdiag, inv_one]
    using integral_cos_half_cpow_mul_sin_half_cpow u 0 hu (by norm_num)

end MetaMathlibExt
