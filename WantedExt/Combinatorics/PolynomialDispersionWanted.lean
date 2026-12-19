/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.PolynomialDispersion

/-!
# Polynomial dispersion statements

The roots and degree of the shift resultant, finiteness of the eligible shift set,
and the empty and order-sensitive cases of dispersion.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialDispersion

/-- For nonzero polynomials `a, b` over a characteristic-zero field, a nonnegative integer `h`
satisfies `deg gcd(a(k), b(k + h)) ≥ 1` exactly when `Resₖ(a(k), b(k + h))` vanishes at `h`.

Sources: Petkovšek, Wilf and Zeilberger, *A = B*, §5.3, for polynomial dispersion,
https://www2.math.upenn.edu/~wilf/AeqB.html; Mathlib, `Polynomial.resultant_eq_zero_iff`,
for the fixed-polynomial resultant criterion. The parameterized target follows the ATLAS
statement (`af_683274fcab3e1db22fee6e41`). -/
public theorem_wanted mem_dispersionShifts_iff_shiftResultant_eval_eq_zero {K : Type*}
    [Field K] [CharZero K] (a b : Polynomial K) (ha : a ≠ 0) (hb : b ≠ 0) (h : ℕ) :
    h ∈ dispersionShifts a b ↔ (shiftResultant a b).eval (h : K) = 0

/-- For nonzero `a, b` over a characteristic-zero field, the Sylvester resultant
of `a(k)` and `b(k + h)` in `k` is a nonzero polynomial in `h` of degree `deg a * deg b`.

Sources: Petkovšek, Wilf and Zeilberger, *A = B*, §5.3, for the dispersion problem,
https://www2.math.upenn.edu/~wilf/AeqB.html; Mathlib, `Polynomial.resultant`, for the Sylvester
construction. The degree and nonvanishing claim is a target from the ATLAS statement
(`af_683274fcab3e1db22fee6e41`), not a proof furnished by those citations. -/
public theorem_wanted shiftResultant_ne_zero_and_natDegree {K : Type*} [Field K] [CharZero K]
    (a b : Polynomial K) (ha : a ≠ 0) (hb : b ≠ 0) :
    shiftResultant a b ≠ 0 ∧ (shiftResultant a b).natDegree = a.natDegree * b.natDegree

/-- Nonzero polynomials `a, b` over a characteristic-zero field have only finitely many
nonnegative integer shifts `h` with `deg gcd(a(k), b(k + h)) ≥ 1`.

Sources: Petkovšek, Wilf and Zeilberger, *A = B*, §5.3, on polynomial dispersion,
https://www2.math.upenn.edu/~wilf/AeqB.html. This target states finiteness of the whole shift set,
as in the ATLAS formulation (`af_683274fcab3e1db22fee6e41`). -/
public theorem_wanted dispersionShifts_finite {K : Type*} [Field K] [CharZero K]
    (a b : Polynomial K) (ha : a ≠ 0) (hb : b ≠ 0) : (dispersionShifts a b).Finite

open scoped Classical in
/-- For nonzero polynomials `a, b` over a characteristic-zero field, their ordered dispersion
is `⊥` exactly when the normalized gcd of `a(k)` and `b(k + h)` is `1` for every `h : ℕ`.

Sources: Petkovšek, Wilf and Zeilberger, *A = B*, §5.3, for the empty-set convention,
https://www2.math.upenn.edu/~wilf/AeqB.html. The use of the normalized gcd is the ATLAS
formulation (`af_683274fcab3e1db22fee6e41`). -/
public theorem_wanted dispersion_eq_bot_iff {K : Type*} [Field K] [CharZero K]
    (a b : Polynomial K) (ha : a ≠ 0) (hb : b ≠ 0) :
    dispersion a b = ⊥ ↔
      ∀ h : ℕ, normalize (EuclideanDomain.gcd a (Polynomial.taylor (h : K) b)) = 1

/-- Dispersion need not be symmetric: over any characteristic-zero field `K`, some nonzero
polynomials `a, b : K[X]` satisfy `dispersion a b ≠ dispersion b a`.

Sources: Petkovšek, Wilf and Zeilberger, *A = B*, §5.3, for the ordered shift convention,
https://www2.math.upenn.edu/~wilf/AeqB.html. The asymmetry assertion is a target from the
ATLAS formulation (`af_683274fcab3e1db22fee6e41`). -/
public theorem_wanted exists_dispersion_ne_swap (K : Type*) [Field K] [CharZero K] :
    ∃ a b : Polynomial K, a ≠ 0 ∧ b ≠ 0 ∧ dispersion a b ≠ dispersion b a

end MathlibExt.Combinatorics.PolynomialDispersion
