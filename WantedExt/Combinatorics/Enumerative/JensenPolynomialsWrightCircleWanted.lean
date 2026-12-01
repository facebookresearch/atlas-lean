/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Analysis.SpecialFunctions.Gamma.TwistedDigamma
public import MathlibExt.Combinatorics.Enumerative.JensenHyperbolicity

/-! # Jensen polynomials of coefficients from Wright's circle method

Statement-only requests from Bal, Haraldson, Males and Thompson's paper on hyperbolicity of
Jensen polynomials. The Jensen polynomial of degree `d` and shift `n` of a sequence `α` is
`J_α^{d,n}(X) = ∑_{j=0}^{d} (d choose j) α(n + j) Xʲ` (Griffin, Ono, Rolen and Zagier); it is
written out in each statement. A real polynomial is hyperbolic when all of its roots are real,
written `p.roots.card = p.natDegree`.
-/

open Filter Asymptotics Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- **An integral formula for $\log \Gamma(1/N)$.** For every real number $N > 0$,
$$
\int_0^\infty \left( \frac{e^{-x}}{x \left(1 - e^{-N x}\right)} - \frac{1}{N x^2} -
\left( \frac{1}{2} - \frac{1}{N} \right) \frac{e^{-x}}{x} \right) dx =
\log \Gamma\left( \frac{1}{N} \right) + \left( \frac{1}{2} - \frac{1}{N} \right) \log \frac{1}{N} -
\frac{1}{2} \log (2\pi).
$$

Source: Jashan Bal, Fern Haraldson, Joshua Males and Ian Thompson, *Jensen Polynomials Associated
with Wright's Circle Method: Hyperbolicity and Turán Inequalities*, INTEGERS 25 (2025),
Article A36, Lemma 2 (`integers-2025-A36-lem-2`). -/
public theorem_wanted integral_exp_div_one_sub_exp_sub_eq_log_Gamma {N : ℝ} (hN : 0 < N) :
    ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-x) / (x * (1 - Real.exp (-(N * x)))) - 1 / (N * x ^ 2) -
          (1 / 2 - 1 / N) * Real.exp (-x) / x) =
      Real.log (Real.Gamma (1 / N)) + (1 / 2 - 1 / N) * Real.log (1 / N) -
        1 / 2 * Real.log (2 * Real.pi)

end

end MetaMathlibExt
