/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

set_option autoImplicit false

@[expose] public section

open MeasureTheory Polynomial

namespace MetaMathlibExt

/-- **Orthogonality and $L^2$-norm of the shifted Legendre polynomials.** For every natural
number $n$, the $n$-th shifted Legendre polynomial $P_n$ (Mathlib's `Polynomial.shiftedLegendre`,
read as a real polynomial) is orthogonal on $[0, 1]$ to every real polynomial $Q$ of degree
strictly less than $n$:
$$ \int_0^1 P_n(x)\, Q(x)\, dx = 0, $$
and its squared $L^2([0, 1])$-norm is
$$ \int_0^1 P_n(x)^2\, dx = \frac{1}{2n + 1}. $$
In particular, $\int_0^1 P_m(x)\, P_n(x)\, dx = \frac{\delta_{m,n}}{2n+1}$ for all
$m, n \in \mathbb{N}$. The degree hypothesis is Mathlib's `Polynomial.degree`, so at $n = 0$
only $Q = 0$ satisfies it. The Kronecker $\delta_{m,n}$ is stated as an `if`.

Sources: F. Beukers, "A note on the irrationality of $\zeta(2)$ and $\zeta(3)$", *Bulletin of
the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269
(https://doi.org/10.1112/blms/11.3.268); G. Szegő, *Orthogonal Polynomials*, 4th ed., American
Mathematical Society Colloquium Publications 23, 1975, §4.3, equation (4.3.3). -/
public theorem_wanted shiftedLegendre_orthogonality (n : ℕ) :
    (∀ Q : ℝ[X], Q.degree < n →
      ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * Q.eval x = 0) ∧
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x ^ 2 =
      1 / (2 * (n : ℝ) + 1) ∧
    ∀ m : ℕ, ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval x *
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
        if m = n then 1 / (2 * (n : ℝ) + 1) else 0

end MetaMathlibExt
