/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integrability and summability of exponential polynomials -/

namespace WantedExt.Analysis.ExponentialPolynomialIntegrabilityWanted

open MeasureTheory
open scoped BigOperators

/-- For a finite family of pairwise distinct complex exponents and complex polynomial
coefficients, the exponential polynomial is integrable on the nonnegative real half-line
if and only if every exponent with a nonzero coefficient polynomial has strictly negative
real part. Its discrete counterpart has summable norms if and only if each such base is
strictly inside the unit disk. The discrete powers have natural exponents and include the
term at index zero, even when a base is zero.

Sontag, [*Mathematical Control Theory*](https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf),
2nd ed. (1998), §7.3, proof of Proposition 7.3.3, p. 328, uses the decay-implies-integrability
direction for entries of impulse kernels. The general criteria and their non-decay directions
are the assertions here, not results attributed to that proposition. They concern the given
nonzero terms, not all eigenvalues of a realization. -/
public theorem_wanted exponential_polynomial_integrability_criteria {ι : Type*} [Fintype ι]
    (lam : ι → ℂ) (p : ι → Polynomial ℂ) (hlam : Function.Injective lam) :
    (IntegrableOn (fun t : ℝ => ∑ i, (p i).eval (t : ℂ) * Complex.exp (lam i * (t : ℂ)))
        (Set.Ici (0 : ℝ)) ↔ ∀ i, p i ≠ 0 → (lam i).re < 0) ∧
    (Summable (fun n : ℕ => ‖∑ i, (p i).eval (n : ℂ) * lam i ^ n‖) ↔
      ∀ i, p i ≠ 0 → ‖lam i‖ < 1)

end WantedExt.Analysis.ExponentialPolynomialIntegrabilityWanted
