/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.Ring.GeomSum

/-!
# Explicit sums of two polynomial squares for cyclotomic polynomials

The elementary polynomial identity is obtained from two telescoping sums.
The prime-power form follows by polynomial expansion at the prime.

Source: Halbeisen, Hungerbühler and Lemmermeyer,
*Geometric Sums as Sums of Two Squares*, INTEGERS 26 (2026), A30,
Proposition 2 and Corollary 3.
<https://math.colgate.edu/~integers/aa30/aa30.pdf>
-/

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

/-- **The alternating polynomial $X_1$.** For a natural number $p$, $X_1$ is the polynomial with
integer coefficients
$$
X_1(x) = \sum_{i=0}^{\lfloor (p+1)/2 \rfloor - 1} (-1)^i x^{p-1-2i}.
$$
For odd $p \ge 5$ this is the even polynomial
$x^{p-1} - x^{p-3} + \dots - (-1)^{(p-1)/2} x^2 + (-1)^{(p-1)/2}$.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Proposition 2. -/
noncomputable def phi4pX1 (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range ((p + 1) / 2),
    (-1 : ℤ) ^ i • X ^ (p - 1 - 2 * i)

/-- **The alternating polynomial $Y_1$.** For a natural number $p$, $Y_1$ is the polynomial with
integer coefficients
$$
Y_1(x) = \sum_{i=0}^{\lfloor (p-1)/2 \rfloor - 1} (-1)^i x^{p-2-2i}.
$$
For odd $p \ge 5$ this is the odd polynomial
$x^{p-2} - x^{p-4} + \dots + (-1)^{(p-1)/2} x^3 - (-1)^{(p-1)/2} x$.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Proposition 2. -/
noncomputable def phi4pY1 (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range ((p - 1) / 2),
    (-1 : ℤ) ^ i • X ^ (p - 2 - 2 * i)

private theorem phi4p_linear_relations (m : ℕ) :
    phi4pX1 (2 * m + 1) - X * phi4pY1 (2 * m + 1) = C ((-1 : ℤ) ^ m) ∧
      X * phi4pX1 (2 * m + 1) + phi4pY1 (2 * m + 1) = X ^ (2 * m + 1) := by
  have hlenX : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hlenY : (2 * m + 1 - 1) / 2 = m := by omega
  have hX : phi4pX1 (2 * m + 1) =
      X * phi4pY1 (2 * m + 1) + C ((-1 : ℤ) ^ m) := by
    unfold phi4pX1 phi4pY1
    rw [hlenX, hlenY, Finset.sum_range_succ]
    have hsum :
        (∑ i ∈ Finset.range m, (-1 : ℤ) ^ i • (X : ℤ[X]) ^ (2 * m + 1 - 1 - 2 * i)) =
          X * ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i • X ^ (2 * m + 1 - 2 - 2 * i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp only [smul_eq_C_mul]
      have hexp : 2 * m + 1 - 1 - 2 * i = (2 * m + 1 - 2 - 2 * i) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsum]
    congr 1
    simp [smul_eq_C_mul]
  refine ⟨by rw [hX]; ring, ?_⟩
  have hstart : phi4pX1 (2 * m + 1) = X ^ (2 * m) +
      ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) • X ^ (2 * m + 1 - 1 - 2 * (i + 1)) := by
    unfold phi4pX1
    rw [hlenX, Finset.sum_range_succ']
    simp [add_comm]
  have hsum :
      X * (∑ i ∈ Finset.range m,
        (-1 : ℤ) ^ (i + 1) • X ^ (2 * m + 1 - 1 - 2 * (i + 1))) =
          -phi4pY1 (2 * m + 1) := by
    unfold phi4pY1
    rw [hlenY, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [smul_eq_C_mul, pow_succ, map_neg, neg_mul, mul_neg, mul_one]
    have hexp : 2 * m + 1 - 1 - 2 * (i + 1) + 1 = 2 * m + 1 - 2 - 2 * i := by omega
    rw [mul_left_comm, ← pow_succ', hexp]
  rw [hstart, mul_add, hsum, ← pow_succ']
  ring

private theorem cyclotomic_four : Polynomial.cyclotomic 4 ℤ = X ^ 2 + 1 := by
  simpa using (Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two)

/-- **The cyclotomic polynomial $\Phi_{4p}$ as a sum of two explicit squares.** Let $p$ be an
odd prime, let $X_1 = \sum_{i=0}^{(p-1)/2} (-1)^i x^{p-1-2i}$ and
$Y_1 = \sum_{i=0}^{(p-3)/2} (-1)^i x^{p-2-2i}$ in $\mathbb{Z}[x]$, and let $\Phi_{4p}$ be the
$4p$-th cyclotomic polynomial over $\mathbb{Z}$. Then $\Phi_{4p} = X_1^2 + Y_1^2$.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Proposition 2. -/
public theorem cyclotomicFourMul_eq_sq_add_sq (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) :
    Polynomial.cyclotomic (4 * p) ℤ =
      phi4pX1 p ^ 2 + phi4pY1 p ^ 2 := by
  have hnot : ¬p ∣ 4 := by
    intro h
    have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv)
  have hcycl : Polynomial.cyclotomic (4 * p) ℤ * (X ^ 2 + 1) = X ^ (2 * p) + 1 := by
    rw [← cyclotomic_four, ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hnot ℤ,
      cyclotomic_four]
    simp [← pow_mul, Nat.mul_comm]
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  obtain ⟨h₁, h₂⟩ := phi4p_linear_relations m
  rw [← hm] at h₁ h₂
  have hsign : (C ((-1 : ℤ) ^ m) : ℤ[X]) ^ 2 = 1 := by
    rw [← map_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]
    norm_num
  have hnorm : (phi4pX1 p ^ 2 + phi4pY1 p ^ 2) * (X ^ 2 + 1) =
      X ^ (2 * p) + 1 := by
    calc
      _ = (phi4pX1 p - X * phi4pY1 p) ^ 2 +
          (X * phi4pX1 p + phi4pY1 p) ^ 2 := by ring
      _ = C ((-1 : ℤ) ^ m) ^ 2 + (X ^ p) ^ 2 := by rw [h₁, h₂]
      _ = _ := by rw [hsign, ← pow_mul, Nat.mul_comm p 2, add_comm]
  apply mul_right_cancel₀ (show (X ^ 2 + 1 : ℤ[X]) ≠ 0 by
    rw [← cyclotomic_four]
    exact Polynomial.cyclotomic_ne_zero 4 ℤ)
  exact hcycl.trans hnorm.symm

/-- **The cyclotomic polynomial $\Phi_{4p^k}$ as a sum of two explicit squares.** Let $p$ be an
odd prime, let $k \ge 1$, let $X_1 = \sum_{i=0}^{(p-1)/2} (-1)^i x^{p-1-2i}$ and
$Y_1 = \sum_{i=0}^{(p-3)/2} (-1)^i x^{p-2-2i}$ in $\mathbb{Z}[x]$, and let $\Phi_{4p^k}$ be the
$4p^k$-th cyclotomic polynomial over $\mathbb{Z}$. Then
$\Phi_{4p^k}(x) = X_1\bigl(x^{p^{k-1}}\bigr)^2 + Y_1\bigl(x^{p^{k-1}}\bigr)^2$.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Corollary 3. -/
public theorem cyclotomicFourMulPow_eq_sq_add_sq (p k : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    Polynomial.cyclotomic (4 * p ^ k) ℤ =
      (phi4pX1 p).comp (X ^ (p ^ (k - 1))) ^ 2 +
        (phi4pY1 p).comp (X ^ (p ^ (k - 1))) ^ 2 := by
  have hexpand (j : ℕ) :
      Polynomial.expand ℤ (p ^ j) (Polynomial.cyclotomic (4 * p) ℤ) =
        Polynomial.cyclotomic (4 * p ^ (j + 1)) ℤ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Polynomial.expand_mul, ih,
        Polynomial.cyclotomic_expand_eq_cyclotomic hp
          (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j + 1 ≠ 0)) 4)]
      congr 1
      ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [← hexpand j, cyclotomicFourMul_eq_sq_add_sq p hp hp2, map_add, map_pow, map_pow]
  simp only [Polynomial.expand_eq_comp_X_pow, Nat.succ_sub_one]


end MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted
