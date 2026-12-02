/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruences for Delannoy numbers

For integers $a,b$ and a natural number $n$, the constant term of $(a x^{-1} + b + a x)^n$
is the coefficient of $x^n$ in $(x^2 + b x + a^2)^n$. The proof shifts the Laurent polynomial
into nonnegative degrees, then compares the degree-$n$ coefficients after rescaling $x$.
For $a = 0$, both coefficients reduce to $b^n$. The equality uses the Laurent-polynomial
formula over all integers, not just in its interpretation with nonnegative color counts.

## References

* Chahinaze Djadi and Hacène Belbachir, *Congruence Properties for the Delannoy Triangle
  Coefficients*, Journal of Integer Sequences 29 (2026), Article 26.5.2, Section 3.
* Zhi-Wei Sun, *Congruences involving generalized central trinomial coefficients*, Science China
  Mathematics 57 (2014), pp. 1375–1400, introduction (definition quoted by Djadi and Belbachir).
* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  INTEGERS 26 (2026), Article A22, Section 1.1.
* The Laurent coefficient shift uses the same approach as the modular version
  `centralTrinomial_cast_eq_coeff` in `MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP`.

The inherited theorem docstring has two stale locators: read "Section 4" as "Section 3" for
Djadi–Belbachir, and "Definitions" as "Section 1.1" for Kohen.
-/

namespace MathlibExt.NumberTheory.DelannoyTriangleWanted

open Polynomial

/-- Bridge to the existing symmetric-case API: the constant
term of `(a x⁻¹ + b + a x)ⁿ`
(`MetaMathlibExt.centralTrinomial a b n`) is `T_n(b, a²)`.

Source: Chahinaze Djadi and Hacène Belbachir,
"Congruence Properties for the Delannoy Triangle
Coefficients", Section 4; Nadav Kohen, *Density and
Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Definitions. -/
public theorem centralTrinomial_eq_generalizedCentralTrinomial
    (a b : ℤ) (n : ℕ) :
    MetaMathlibExt.centralTrinomial a b n =
      MetaMathlibExt.generalizedCentralTrinomial b (a ^ 2) n := by
  let Q : Polynomial ℤ := C a * X ^ 2 + C b * X + C a
  let G : Polynomial ℤ := X ^ 2 + C b * X + C (a ^ 2)
  -- Multiplication by `T (-1)` shifts every coefficient down by one degree.
  have hshift : MetaMathlibExt.trinomialLaurent a b = Q.toLaurent * LaurentPolynomial.T (-1) := by
    simp only [Q, map_add, toLaurent_C_mul_eq, toLaurent_X_pow, toLaurent_X, toLaurent_C,
      add_mul, LaurentPolynomial.mul_T_assoc]
    norm_num [MetaMathlibExt.trinomialLaurent]
    ac_rfl
  have hcoeff : MetaMathlibExt.centralTrinomial a b n = (Q ^ n).coeff n := by
    rw [MetaMathlibExt.centralTrinomial, hshift, mul_pow, ← map_pow, LaurentPolynomial.T_pow,
      LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply]
    simp only [mul_neg_one, neg_neg, zero_add, mul_one, LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
  rw [hcoeff, MetaMathlibExt.generalizedCentralTrinomial]
  change (Q ^ n).coeff n = (G ^ n).coeff n
  by_cases ha : a = 0
  · subst a
    have hQ : Q = X * C b := by simp [Q, mul_comm]
    have hG : G = X * (X + C b) := by
      simp only [G, zero_pow (by decide : (2 : ℕ) ≠ 0), map_zero, add_zero]
      ring
    rw [hQ, hG, mul_pow, mul_pow]
    simp [coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  · -- The substitution scales coefficient `n` by `a ^ n` on both sides.
    have hcomp : G.comp (C a * X) = C a * Q := by
      simp only [G, Q, add_comp, pow_comp, X_comp, C_mul_comp, C_comp, map_pow]
      ring
    have hscaled := congrArg (fun f : Polynomial ℤ => f.coeff n) (pow_comp G (C a * X) n)
    simp only [comp_C_mul_X_coeff, hcomp, mul_pow, ← map_pow, coeff_C_mul] at hscaled
    exact mul_left_cancel₀ (pow_ne_zero n ha) (by simpa only [mul_comm] using hscaled.symm)

end MathlibExt.NumberTheory.DelannoyTriangleWanted
