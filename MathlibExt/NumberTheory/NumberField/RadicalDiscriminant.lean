/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Basic

/-!
# Discriminant of a radical power basis

## References

* J. S. Milne, *Algebraic Number Theory*, §2, pp. 37–38.
-/

namespace Algebra
open Polynomial

/-- **Discriminant of a radical power basis.** Let $1,\theta,\ldots,\theta^{n-1}$ be a
power basis over $\mathbb Q$ with minimal polynomial $X^n-a$, $n>0$. Its discriminant is
$(-1)^{n(n-1)/2} n^n ((-1)^{n+1}a)^{n-1}$. This is the discriminant of the specified basis,
not necessarily the field discriminant.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), §2, pp. 37–38, trinomial discriminant before Example 2.36, specialized to $X^n-a$. -/
public theorem discr_powerBasis_radical {K : Type*} [Field K] [Algebra ℚ K] (B : PowerBasis ℚ K)
    {n : ℕ} (hn : 0 < n) {a : ℚ} (h : minpoly ℚ B.gen = X ^ n - C a) :
    discr ℚ B.basis = (-1) ^ (n * (n - 1) / 2) * (n : ℚ) ^ n * ((-1) ^ n * -a) ^ (n - 1) := by
  let := B.finite
  have hdim : B.dim = n := by rw [← B.natDegree_minpoly, h, natDegree_X_pow_sub_C]
  have hnorm : norm ℚ B.gen = (-1)^n * -a := by
    rw [PowerBasis.norm_gen_eq_coeff_zero_minpoly, hdim, h]
    simp [coeff_X_pow, hn.ne]
  rw [discr_powerBasis_eq_norm, h, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
    map_mul, map_pow, aeval_X, aeval_C, map_mul, map_pow, hnorm, Algebra.norm_algebraMap,
    B.finrank, hdim, mul_assoc]

end Algebra
