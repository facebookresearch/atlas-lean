/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Finite free additive convolution

The symmetric additive convolution of two polynomials at a fixed degree bound.

## References

* Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Finite free convolutions of
  polynomials*, Probability Theory and Related Fields 182 (2022), Definition 1.1 of
  [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2).
-/

@[expose] public section

namespace Polynomial

open scoped BigOperators

/-- **Finite free additive convolution of polynomials.** For polynomials $p,q$ over a
characteristic-zero field of degree at most $d$, the coefficient of $X^{d-k}$ for
$0 \le k \le d$ in the symmetric additive convolution is
$$\sum_{i+j=k} \frac{(d-i)!(d-j)!}{d!(d-k)!}\,[X^{d-i}]p\,[X^{d-j}]q.$$
The inputs need not be monic. The operation uses the supplied bound $d$, not the maximum of
the two degrees. Using ordinary coefficients incorporates the alternating signs in the source,
since $(-1)^{i+j}=(-1)^k$. -/
noncomputable def finiteFreeAdditiveConvolution {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (p q : Polynomial K) : Polynomial K :=
  ∑ k ∈ Finset.range (d + 1),
    C (∑ ij ∈ Finset.antidiagonal k,
      ((Nat.factorial (d - ij.1) : K) * (Nat.factorial (d - ij.2) : K) /
        ((Nat.factorial d : K) * (Nat.factorial (d - k) : K))) *
        p.coeff (d - ij.1) * q.coeff (d - ij.2)) * X ^ (d - k)

end Polynomial

end
