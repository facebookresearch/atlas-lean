/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial character sums for the square of the linear modulus

## References

* K. Conrad, *L-functions for Gauss and Jacobi sums*, §2.
-/

open Polynomial Finset
open scoped Polynomial

namespace FiniteField
variable {F : Type*} [Field F] [Fintype F]

omit [Field F] in
private lemma sum_coords {n : ℕ} (w : (Fin (n + 1) → F) → ℂ) :
    ∑ c, w c = ∑ a : F, ∑ d : Fin n → F, w (Fin.cons a d) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => F)).sum_comp w, Fintype.sum_prod_type]
  rfl

private lemma higher_gauss (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : χ ≠ 1 ∨ ψ ≠ 1) (n : ℕ) :
    ∑ c : Fin (n+2) → F, χ (c 0) * ψ (c 1 / c 0) = 0 := by
  classical
  rw [sum_coords]; simp only [Fin.cons_zero, Fin.cons_one]
  simp_rw [sum_coords (n := n)]
  simp only [Fin.cons_zero, sum_const, card_univ]
  by_cases hψ : ψ = 1
  · subst ψ
    simp only [one_apply, mul_one, nsmul_eq_mul, sum_const, card_univ]
    simp only [← mul_sum, MulChar.sum_eq_zero_of_ne_one (h.resolve_right (not_not_intro rfl)),
      mul_zero]
  · apply sum_eq_zero; intro a _
    by_cases ha : a = 0
    · simp [ha, MulChar.map_zero]
    · simp only [nsmul_eq_mul, ← mul_sum]
      have H := Equiv.sum_comp (Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha)) (fun x => ψ x)
      simp only [Equiv.mulRight₀_apply] at H
      simp_rw [div_eq_mul_inv]; rw [H, AddChar.sum_eq_zero_of_ne_one hψ]; simp

/-- **Monic coefficients for the square-linear modulus.** Over a finite field $F$, let $\chi$ and
$\psi$ be complex multiplicative and additive characters of $F$, not both trivial. Weight a
monic polynomial with constant and linear coefficients $a,b$ by $\chi(a)\psi(b/a)$, with weight
zero if $a=0$. The sums at degrees zero, one and at least two are respectively $1$,
$G(\chi^{-1},\psi)$ and $0$. The monic degree-$n$ polynomials are indexed by their $n$ free
coefficients.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf), §2, Theorems 2.1–2.2, (2.1)–(2.2), pp. 1–2. -/
public theorem gauss_monic_coefficient (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (h : χ ≠ 1 ∨ ψ ≠ 1) (n : ℕ) :
    (∑ c : Fin n → F, let P : F[X] := X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)
      χ (P.coeff 0) * ψ (P.coeff 1 / P.coeff 0)) =
        match n with | 0 => 1 | 1 => gaussSum χ⁻¹ ψ | _ + 2 => 0 := by
  classical
  cases n with
  | zero => simp [coeff_one]
  | succ n =>
    cases n with
    | zero =>
      simp only [pow_one, coeff_add, coeff_X_zero, coeff_X_one, zero_add]
      rw [sum_coords]; simp only [Fintype.sum_unique]
      rw [gaussSum, ← Equiv.sum_comp (Equiv.inv F) (fun a => χ⁻¹ a * ψ a)]
      apply sum_congr rfl; intro a _; simp [MulChar.inv_apply']
    | succ n =>
      convert higher_gauss χ ψ h n using 1
      apply sum_congr rfl; intro c _
      have coeff (k : Fin (n+2)) :
          (X^(n+2) + ∑ i : Fin (n+2), monomial (i : ℕ) (c i) : F[X]).coeff k = c k := by
        rw [coeff_add, coeff_X_pow, ite_eq_right (by omega : k.val ≠ n+2), zero_add,
          finsetSum_coeff]
        simp only [coeff_monomial]; rw [sum_eq_single k]
        · simp
        · intro j _ hj; simp [show k.val ≠ j.val from fun e => hj (Fin.ext e.symm)]
        · simp
      have h₀ := coeff (0 : Fin (n+2))
      have h₁ := coeff (1 : Fin (n+2))
      simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
      simp only [h₀, h₁]

end FiniteField
