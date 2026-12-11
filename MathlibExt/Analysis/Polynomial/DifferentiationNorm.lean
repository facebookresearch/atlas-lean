/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Differentiation in the coefficient maximum norm

On polynomials of degree at most $n$, the largest coefficient norm of the $k$-th derivative
on the coefficient unit ball is the falling factorial of $n$ of order $k$. Without a degree
bound the first derivative is an unbounded operator.
-/

public section

open Set Polynomial

namespace PolynomialDifferentiation

private theorem smul_sup (a : ℝ) (p : ℝ[X]) : (a • p).supNorm = ‖a‖ * p.supNorm := by
  obtain ⟨i, hi⟩ := (a • p).exists_eq_supNorm
  obtain ⟨j, hj⟩ := p.exists_eq_supNorm
  refine le_antisymm ?_ ?_
  · rw [hi, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (p.le_supNorm i) (norm_nonneg _)
  · rw [hj, ← norm_mul]
    simpa only [← smul_eq_mul, ← AddMonoidAlgebra.coeff_smul_apply] using (a • p).le_supNorm j

/-- **The coefficient maximum norm on real polynomials.**
On $\mathbb R[X]$ the maximum of the absolute values of the coefficients is a real seminorm
whose zero set is just the zero polynomial. Thus it is a norm of real vector spaces; it is not
assumed to be a submultiplicative ring norm. The maximum for the zero polynomial is zero.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.2, Exercise 8.2.11(a), p. 32. -/
theorem exists_coefficient_norm : ∃ q : Seminorm ℝ ℝ[X],
    (∀ p : ℝ[X], q p = p.supNorm) ∧ ∀ p, q p = 0 ↔ p = 0 := by
  let q : Seminorm ℝ ℝ[X] :=
    { toFun := supNorm
      map_zero' := supNorm_zero
      add_le' := fun p r => by
        obtain ⟨i, hi⟩ := (p + r).exists_eq_supNorm
        rw [hi, coeff_add]
        exact (norm_add_le _ _).trans (add_le_add (p.le_supNorm i) (r.le_supNorm i))
      neg' := fun p => by simpa using smul_sup (-1) p
      smul' := smul_sup }
  exact ⟨q, fun _ => rfl, fun p => p.supNorm_eq_zero_iff⟩

private theorem derivative_bound (p : ℝ[X]) (n k : ℕ) (hn : p.natDegree ≤ n) :
    (derivative^[k] p).supNorm ≤ (n.descFactorial k : ℝ) * p.supNorm := by
  obtain ⟨i, hi⟩ := (derivative^[k] p).exists_eq_supNorm
  rw [hi, coeff_iterate_derivative, nsmul_eq_mul, norm_mul, Real.norm_natCast]
  by_cases h : i + k ≤ n
  · exact mul_le_mul (by exact_mod_cast Nat.descFactorial_le k h) (p.le_supNorm _) (norm_nonneg _)
      (Nat.cast_nonneg _)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + k), norm_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) p.supNorm_nonneg

private theorem monomial_value (n k : ℕ) :
    (derivative^[k] (X ^ n : ℝ[X])).supNorm = n.descFactorial k := by
  rw [iterate_derivative_X_pow_eq_C_mul, C_mul_X_pow_eq_monomial, supNorm_monomial,
    Real.norm_natCast]

/-- **Sharp norm of iterated differentiation on degree-bounded polynomials.**
For nonnegative integers $n,k$, among real polynomials of degree at most $n$ whose coefficients
have absolute value at most one, the largest coefficient maximum norm of the $k$-th derivative
is $n(n-1)\cdots(n-k+1)$. The value is one for $k=0$ and zero for $k>n$. The monomial $X^n$
attains the maximum.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.11(b), p. 32, suggests testing first derivatives on monomials to prove unboundedness. The
sharp finite-degree maximum for every derivative order and its attainment are derived here. -/
theorem isGreatest_derivative_unitBall (n k : ℕ) :
    IsGreatest {y : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.supNorm ≤ 1 ∧
      (derivative^[k] p).supNorm = y} (n.descFactorial k : ℝ) ∧
      (derivative^[k] (X ^ n : ℝ[X])).supNorm = n.descFactorial k := by
  refine ⟨⟨⟨X ^ n, by simp, by simp [X_pow_eq_monomial], monomial_value n k⟩, ?_⟩,
    monomial_value n k⟩
  rintro _ ⟨p, hn, hp, rfl⟩
  exact (derivative_bound p n k hn).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hp)

/-- **Differentiation is unbounded in the coefficient maximum norm.**
Among real polynomials whose largest absolute coefficient is one, the largest absolute
coefficients of their first derivatives have no finite upper bound.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.2, Exercise 8.2.11(b), p. 32. The monomial witnesses follow the exercise's hint. -/
theorem not_bddAbove_derivative_unitSphere :
    ¬ BddAbove {y : ℝ | ∃ p : ℝ[X], p.supNorm = 1 ∧ p.derivative.supNorm = y} := by
  apply not_bddAbove_iff.mpr
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact ⟨n, ⟨X ^ n, by simp [X_pow_eq_monomial], by simpa using monomial_value n 1⟩, hn⟩

end PolynomialDifferentiation
