/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Polynomial dispersion

Nonnegative shifts for which two polynomials share a nonconstant factor, the supremum of
those shifts, and the Sylvester resultant as a polynomial in the shift.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialDispersion

open Polynomial

variable {K : Type*}

/-- The nonnegative integer shifts `h` for which `gcd(a(k), b(k + h))` has degree at least one.

Source: ATLAS, *Dispersion of two polynomials* (`af_683274fcab3e1db22fee6e41`),
following Petkovšek, Wilf and Zeilberger, *A = B*, §5.3,
https://www2.math.upenn.edu/~wilf/AeqB.html. -/
noncomputable def dispersionShifts [Field K] (a b : Polynomial K) : Set ℕ := by
  classical
  exact {h | 1 ≤ (EuclideanDomain.gcd a (taylor (h : K) b)).natDegree}

/-- The largest nonnegative integer shift `h` for which `a(k)` and `b(k + h)` have a
nonconstant common factor, when that shift set is finite and nonempty. This definition uses
`WithBot ℕ`; its supremum is `⊥` for an empty or unbounded shift set.

Source: ATLAS, *Dispersion of two polynomials* (`af_683274fcab3e1db22fee6e41`),
following Petkovšek, Wilf and Zeilberger, *A = B*, §5.3,
https://www2.math.upenn.edu/~wilf/AeqB.html. -/
noncomputable def dispersion [Field K] (a b : Polynomial K) : WithBot ℕ :=
  sSup (((↑) : ℕ → WithBot ℕ) '' dispersionShifts a b)

/-- The polynomial `R(h) = Resₖ(a(k), b(k + h))` for nonzero `a` and `b`.
In the nested polynomial type, the outer variable is `k` and the coefficient variable is `h`.
The Sylvester matrix uses the degrees of `a` and `b` in `k`.

Sources: Petkovšek, Wilf and Zeilberger, *A = B*, §5.3, for dispersion,
https://www2.math.upenn.edu/~wilf/AeqB.html; Mathlib, `Polynomial.resultant` and
`Polynomial.taylor`, for the Sylvester construction and shift. The resultant in the shift
variable follows the ATLAS formulation (`af_683274fcab3e1db22fee6e41`). -/
noncomputable def shiftResultant [CommRing K] (a b : Polynomial K) : Polynomial K :=
  resultant (a.map C) (taylor (X : Polynomial K) (b.map C)) a.natDegree b.natDegree

end MathlibExt.Combinatorics.PolynomialDispersion
