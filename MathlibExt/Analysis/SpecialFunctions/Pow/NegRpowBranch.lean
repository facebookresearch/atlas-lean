/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-!
# Derivative of a negative real power branch

For a fixed integer branch index, a negative real base defines a smooth complex-valued
function of a real exponent by multiplying a positive real power by a complex exponential.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Derivative of a branch of $\lambda^x$ for negative $\lambda$.** Let $\lambda < 0$ be real
and $m$ an integer, and consider the branch $\lambda^y = (-\lambda)^y e^{i\pi(2m+1)y}$, a function
of real $y$ with complex values, where $(-\lambda)^y$ is the real power of the positive number
$-\lambda$. For every real $x$ this function has derivative
$\lambda^x \bigl(i\pi(2m+1) + \ln(-\lambda)\bigr)$ at $x$. The branch corresponds to the
journal proof's evaluation $\ln(-1) = i\pi(2m+1)$.

The case of a positive base, where $\lambda^x$ has derivative $\lambda^x \ln \lambda$, is standard
and is not part of this statement.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Lemma 14
(`jis-2024-24.6.2-lem-14`). -/
public theorem hasDerivAt_neg_rpow_branch (lam : ℝ) (hlam : lam < 0) (m : ℤ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => (((-lam) ^ y : ℝ) : ℂ) * Complex.exp (Real.pi * (2 * m + 1) * y * Complex.I))
      ((((-lam) ^ x : ℝ) : ℂ) * Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I) *
        (Real.pi * (2 * m + 1) * Complex.I + Real.log (-lam))) x := by
  have hpow :=
    (Real.hasStrictDerivAt_const_rpow (neg_pos.mpr hlam) x).hasDerivAt.ofReal_comp
  have hexp :=
    (((hasDerivAt_id x).const_mul (Real.pi * (2 * m + 1))).ofReal_comp.mul_const
      Complex.I).cexp
  convert hpow.mul hexp using 1
  · funext y
    simp [Complex.ofReal_mul, Complex.ofReal_add]
  · simp [Complex.ofReal_mul, Complex.ofReal_add]
    ring

end

end MetaMathlibExt
