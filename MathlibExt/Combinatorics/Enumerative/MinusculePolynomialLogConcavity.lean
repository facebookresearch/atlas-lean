/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-concavity for type-A minuscule polynomials

We prove log-concavity directly from the coefficient formula, using the binomial coefficient
recurrence twice to compare consecutive odd-indexed terms of a binomial row.
We also prove coefficientwise nonnegativity of $N_n^2 - N_{n+1}N_{n-1}$ for all natural
$n$ (with $N_0$ as the predecessor at zero). For the odd coefficients in the support,
one summand of Vandermonde's identity suffices after applying the binomial closed form.

## References

* Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of Type A*,
  Journal of Integer Sequences 28 (2025), Article 25.1.2, pp. 1–15, equation (1.1) and Corollary 7.
  The proof here uses (1.1) directly; the paper deduces Corollary 7 from real-rootedness.
  For $x$-log-concavity we use Proposition 9 (p. 5) to obtain the coefficient formula
  of Theorem 14 (pp. 10–11), and prove its sign by binomial estimates.
* Petter Brändén, *Unimodality, Log-Concavity, Real-Rootedness and Beyond*, in *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015, pp. 437–483, Lemma 7.1.1, supplies the
  real-rootedness implication used in the paper's proof.
-/

namespace MetaMathlibExt

open Polynomial

private theorem coeff_minusculePolynomialA (n k : ℕ) :
    (minusculePolynomialA n).coeff k =
      if k ∈ Finset.Icc 1 (n - 1) then
        (k : ℚ) * ((n : ℚ) - k) * (2 * n + 2).choose (2 * k + 1) / (4 * n + 2)
      else 0 := by
  simp only [minusculePolynomialA, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]

-- Apply the adjacent binomial recurrence twice, keeping it in cross-multiplied form.
private theorem choose_add_two_mul (m j : ℕ) (hj : j + 2 ≤ m) :
    (m.choose (j + 2) : ℚ) * (((j : ℚ) + 1) * (j + 2)) =
      (m.choose j : ℚ) * (((m : ℚ) - j) * (m - j - 1)) := by
  have step (i : ℕ) (hi : i ≤ m) :
      (m.choose (i + 1) : ℚ) * ((i : ℚ) + 1) =
        (m.choose i : ℚ) * ((m : ℚ) - i) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq m i)
    push_cast [Nat.cast_sub hi] at h
    exact h
  have h₀ := step j (by omega)
  have h₁ := step (j + 1) (by omega)
  push_cast at h₁
  linear_combination ((j : ℚ) + 1) * h₁ + ((m : ℚ) - j - 1) * h₀

private theorem choose_add_two_logConcave (m j : ℕ) (hj : j + 4 ≤ m) :
    (m.choose j : ℚ) * m.choose (j + 4) ≤ (m.choose (j + 2) : ℚ) ^ 2 := by
  let b (i : ℕ) : ℚ := m.choose i
  let loDenom : ℚ := ((j : ℚ) + 1) * (j + 2)
  let hiDenom : ℚ := ((j : ℚ) + 3) * (j + 4)
  let loNum : ℚ := ((m : ℚ) - j) * (m - j - 1)
  let hiNum : ℚ := ((m : ℚ) - j - 2) * (m - j - 3)
  have hlo : b (j + 2) * loDenom = b j * loNum := choose_add_two_mul m j (by omega)
  have hhi : b (j + 4) * hiDenom = b (j + 2) * hiNum := by
    have h := choose_add_two_mul m (j + 2) hj
    push_cast at h
    dsimp [b, hiDenom, hiNum]
    linear_combination h
  have hbound : (j : ℚ) + 4 ≤ m := by exact_mod_cast hj
  have hden : loDenom ≤ hiDenom := by
    dsimp [loDenom, hiDenom]
    gcongr <;> norm_num
  have hnum₀ : 0 ≤ (m : ℚ) - j - 2 := by linarith
  have hnum₁ : 0 ≤ (m : ℚ) - j - 3 := by linarith
  have hnum : hiNum ≤ loNum := by
    dsimp [hiNum, loNum]
    exact mul_le_mul (by linarith) (by linarith) hnum₁ (by linarith)
  have hpos : 0 < loNum * hiDenom := by
    have h₀ : 0 < (m : ℚ) - j := by linarith
    have h₁ : 0 < (m : ℚ) - j - 1 := by linarith
    dsimp [loNum, hiDenom]
    positivity
  change b j * b (j + 4) ≤ b (j + 2) ^ 2
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (b j * loNum) * (b (j + 4) * hiDenom) := by ring
    _ = (b (j + 2) * loDenom) * (b (j + 2) * hiNum) := by rw [← hlo, hhi]
    _ = b (j + 2) ^ 2 * (loDenom * hiNum) := by ring
    _ ≤ b (j + 2) ^ 2 * (hiDenom * loNum) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hden hnum (mul_nonneg hnum₀ hnum₁) (by dsimp [hiDenom]; positivity))
        (sq_nonneg _)
    _ = _ := by ring

/-- **Log-concavity of the coefficients of the minuscule polynomials.** Let $N_{n,k}$ be the
coefficient of $x^k$ in the type-A minuscule polynomial $N_n(x)$. For all natural numbers $n$
and $k$, $N_{n,k-1} N_{n,k+1} \le N_{n,k}^2$, where for $k = 0$ the index $k - 1$ is read as $0$.

The cases outside $n \ge 1$, $1 \le k \le n - 1$ hold because the coefficients involved vanish.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Corollary 7. -/
public theorem minusculePolynomialA_coeff_logConcave (n k : ℕ) :
    (minusculePolynomialA n).coeff (k - 1) * (minusculePolynomialA n).coeff (k + 1) ≤
      (minusculePolynomialA n).coeff k ^ 2 := by
  by_cases hlow : k ≤ 1
  · rw [coeff_minusculePolynomialA n (k - 1),
      ite_eq_right (by simp only [Finset.mem_Icc]; omega), zero_mul]
    exact sq_nonneg _
  by_cases hhigh : n ≤ k + 1
  · rw [coeff_minusculePolynomialA n (k + 1),
      ite_eq_right (by simp only [Finset.mem_Icc]; omega), mul_zero]
    exact sq_nonneg _
  let w (i : ℕ) : ℚ := (i : ℚ) * ((n : ℚ) - i)
  let b (i : ℕ) : ℚ := (2 * n + 2).choose (2 * i + 1)
  let c : ℚ := (4 * (n : ℚ) + 2)⁻¹
  have hcoeff (i : ℕ) (hi : i ∈ Finset.Icc 1 (n - 1)) :
      (minusculePolynomialA n).coeff i = (w i * b i) * c := by
    simp only [coeff_minusculePolynomialA, ite_eq_left hi, div_eq_mul_inv, w, b, c]
  have hindex (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i < n) : i ∈ Finset.Icc 1 (n - 1) :=
    Finset.mem_Icc.mpr ⟨hi₁, by omega⟩
  rw [hcoeff (k - 1) (hindex _ (by omega) (by omega)),
    hcoeff (k + 1) (hindex _ (by omega) (by omega)), hcoeff k (hindex _ (by omega) (by omega))]
  have hbin : b (k - 1) * b (k + 1) ≤ b k ^ 2 := by
    have e₁ : 2 * (k - 1) + 1 + 2 = 2 * k + 1 := by omega
    have e₂ : 2 * (k - 1) + 1 + 4 = 2 * (k + 1) + 1 := by omega
    simpa only [b, e₁, e₂] using
      choose_add_two_logConcave (2 * n + 2) (2 * (k - 1) + 1) (by omega)
  have hk : (↑(k - 1 : ℕ) : ℚ) * ↑(k + 1 : ℕ) ≤ (k : ℚ) ^ 2 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    nlinarith
  have hn : ((n : ℚ) - ↑(k - 1 : ℕ)) * ((n : ℚ) - ↑(k + 1 : ℕ)) ≤ ((n : ℚ) - k) ^ 2 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    nlinarith
  have hw : w (k - 1) * w (k + 1) ≤ w k ^ 2 := by
    have hsub (i : ℕ) (hi : i ≤ n) : 0 ≤ (n : ℚ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
    calc
      _ = ((↑(k - 1 : ℕ) : ℚ) * ↑(k + 1 : ℕ)) *
          (((n : ℚ) - ↑(k - 1 : ℕ)) * ((n : ℚ) - ↑(k + 1 : ℕ))) := by dsimp [w]; ring
      _ ≤ (k : ℚ) ^ 2 * ((n : ℚ) - k) ^ 2 :=
        mul_le_mul hk hn (mul_nonneg (hsub _ (by omega)) (hsub _ (by omega))) (sq_nonneg _)
      _ = _ := by dsimp [w]; ring
  calc
    _ = (w (k - 1) * w (k + 1) * (b (k - 1) * b (k + 1))) * c ^ 2 := by ring
    _ ≤ (w k ^ 2 * b k ^ 2) * c ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hw hbin (by dsimp [b]; positivity) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

-- Expand the three closed forms after multiplying by the common factor `X^2`.
private theorem minuscule_turan_expand (n : ℕ) :
    C 64 * expand ℚ 2 (minusculePolynomialA (n + 1) ^ 2 -
      minusculePolynomialA (n + 2) * minusculePolynomialA n) =
      (1 + X) ^ (4 * n + 4) + (1 - X) ^ (4 * n + 4) -
        C 2 * (1 + C (8 * (n : ℚ) ^ 2 + 16 * n + 6) * X ^ 2 + X ^ 4) *
          (1 - X ^ 2) ^ (2 * n) := by
  apply mul_left_cancel₀ (a := C (4 : ℚ) * X ^ 2) (by simp)
  have closed (i : ℕ) :
      C 16 * X * expand ℚ 2 (minusculePolynomialA (n + i)) =
        (C (2 * ((n : ℚ) + i)) * X - (1 + X ^ 2)) * (1 + X) ^ (2 * n + 2 * i) +
        (C (2 * ((n : ℚ) + i)) * X + (1 + X ^ 2)) * (1 - X) ^ (2 * n + 2 * i) := by
    rw [expand_eq_comp_X_pow]
    have h := minusculePolynomialA_comp_sq (n + i)
    rw [Nat.mul_add, pow_add (1 + X) _ 2, pow_add (1 - X) _ 2] at h
    push_cast at h
    rw [h]
    simp only [map_mul, map_add, map_ofNat, map_one]
    ring
  have h0 := closed 0
  have h1 := closed 1
  have h2 := closed 2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.mul_zero, Nat.mul_one,
    add_zero] at h0 h1 h2
  rw [show (2 : ℕ) * 2 = 4 by decide] at h2
  rw [map_sub, map_pow, map_mul]
  rw [show 4 * n + 4 = 2 * n + 2 * n + 4 by omega]
  rw [show (1 : ℚ[X]) - X ^ 2 = (1 + X) * (1 - X) by ring, mul_pow]
  simp only [pow_add, map_mul, map_add, map_pow, map_ofNat, map_natCast, map_one] at h0 h1 h2 ⊢
  calc
    _ = ((C 16 * X * expand ℚ 2 (minusculePolynomialA (n + 1))) ^ 2 -
        (C 16 * X * expand ℚ 2 (minusculePolynomialA (n + 2))) *
          (C 16 * X * expand ℚ 2 (minusculePolynomialA n))) := by
      simp only [map_ofNat]
      ring
    _ = _ := by
      simp only [map_ofNat]
      rw [h0, h1, h2]
      ring

private theorem coeff_one_sub_X_pow_rat (n k : ℕ) :
    (((1 : ℚ[X]) - X) ^ n).coeff k = (-1 : ℚ) ^ k * n.choose k := by
  rw [sub_eq_add_neg, add_comm, add_pow, finsetSum_coeff]
  have hx : (-X : ℚ[X]) = C (-1 : ℚ) * X := by rw [map_neg, map_one, neg_one_mul]
  trans ∑ i ∈ Finset.range (n + 1), if k = i then (-1 : ℚ) ^ i * n.choose i else 0
  · apply Finset.sum_congr rfl
    intro i _
    rw [hx, mul_pow, ← map_pow, one_pow, mul_one, ← C_eq_natCast, mul_right_comm, ← map_mul,
      coeff_C_mul_X_pow]
  · rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simp only [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

private theorem minuscule_turan_coeff (n k : ℕ) (hk : 2 ≤ k) :
    32 * (minusculePolynomialA (n + 1) ^ 2 -
      minusculePolynomialA (n + 2) * minusculePolynomialA n).coeff k =
      ((4 * n + 4).choose (2 * k) : ℚ) - (-1 : ℚ) ^ k *
        ((2 * n).choose k + ((2 * n).choose (k - 2) : ℚ) -
          (8 * (n : ℚ) ^ 2 + 16 * n + 6) * (2 * n).choose (k - 1)) := by
  have h := congrArg (fun f : ℚ[X] => f.coeff (2 * k)) (minuscule_turan_expand n)
  have hexp : (1 : ℚ[X]) - X ^ 2 = expand ℚ 2 (1 - X) := by simp
  have hs (j : ℕ) : (-1 : ℚ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_expand_mul' (by decide : 0 < 2),
    coeff_one_add_X_pow, coeff_one_sub_X_pow_rat, hs, one_mul] at h
  simp only [mul_assoc, add_mul, one_mul, coeff_add, coeff_C_mul, coeff_X_pow_mul'] at h
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 2 * k - 2 = 2 * (k - 1) by omega, show 2 * k - 4 = 2 * (k - 2) by omega,
    hexp, ← map_pow] at h
  simp only [coeff_expand_mul' (by decide : 0 < 2), coeff_one_sub_X_pow_rat] at h
  have hk₁ : (-1 : ℚ) ^ (k - 1) = -((-1 : ℚ) ^ k) := by
    conv_rhs => rw [show k = k - 1 + 1 by omega, pow_succ]
    ring
  have hk₂ : (-1 : ℚ) ^ (k - 2) = (-1 : ℚ) ^ k := by
    conv_rhs => rw [show k = k - 2 + 2 by omega, pow_add]
    norm_num
  rw [hk₁, hk₂] at h
  rw [coeff_sub]
  linear_combination h / 2

-- The products have no terms below degree two or above the sum of the two row bounds.
private theorem coeff_minuscule_mul_eq_zero (a b k : ℕ) (hk : k < 2 ∨ a + b - 2 < k) :
    (minusculePolynomialA a * minusculePolynomialA b).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  rw [coeff_minusculePolynomialA, coeff_minusculePolynomialA]
  split_ifs with h₁ h₂
  · simp only [Finset.mem_Icc] at h₁ h₂
    omega
  all_goals simp

-- In the even case the two neighbouring binomial coefficients are bounded by the middle one
-- times the row length. This is the adjacent-binomial recurrence in each direction.
private theorem adjacent_choose_le (m i : ℕ) (hi : i < m) :
    m.choose (i + 1) + m.choose (i - 1) ≤ 2 * m * m.choose i := by
  have right (j : ℕ) : m.choose (j + 1) ≤ m * m.choose j := by
    calc
      _ ≤ m.choose (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = m.choose j * (m - j) := Nat.choose_succ_right_eq m j
      _ ≤ m * m.choose j := by rw [mul_comm m]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hleft : m.choose (i - 1) ≤ m * m.choose i := by
    rw [← Nat.choose_symm (show i - 1 ≤ m by omega), ← Nat.choose_symm (Nat.le_of_lt hi)]
    rcases eq_or_ne i 0 with rfl | hi₀
    · simp only [Nat.zero_sub, Nat.sub_zero, Nat.choose_self, mul_one]
      omega
    · rw [show m - (i - 1) = (m - i) + 1 by omega]
      exact right _
  rw [mul_assoc, two_mul]
  exact Nat.add_le_add (right _) hleft

private theorem choose_four_le_of_bounds (m j : ℕ) (hj : 4 ≤ j) (hj' : j + 4 ≤ m) :
    m.choose 4 ≤ m.choose j := by
  have rising (i : ℕ) (hi : 4 ≤ i) (hi' : i ≤ m / 2) : m.choose 4 ≤ m.choose i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ m / 2
  · exact rising j hj h
  · rw [← Nat.choose_symm (show j ≤ m by omega)]
    exact rising (m - j) (by omega) (by omega)

private theorem quadratic_le_choose_four (n : ℕ) (hn : 2 ≤ n) :
    8 * n ^ 2 + 16 * n + 6 ≤ (2 * n + 4).choose 4 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n := 2 * n + 4) (k := 4)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero] at h
  rw [show 2 * n + 4 - 1 = 2 * n + 3 by omega, show 2 * n + 4 - 2 = 2 * n + 2 by omega,
    show 2 * n + 4 - 3 = 2 * n + 1 by omega, show Nat.factorial 4 = 24 by decide] at h
  have h12 : 12 ≤ (n + 2) * (n + 1) := by
    exact Nat.mul_le_mul (show 4 ≤ n + 2 by omega) (show 3 ≤ n + 1 by omega)
  apply Nat.le_of_mul_le_mul_left (c := 24) _ (by decide)
  rw [← h]
  calc
    _ = 4 * (12 * ((2 * n + 1) * (2 * n + 3))) := by ring
    _ ≤ 4 * (((n + 2) * (n + 1)) * ((2 * n + 1) * (2 * n + 3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h12)
    _ = _ := by ring

private theorem minuscule_turan_nonneg (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ 2 * n) :
    0 ≤ ((4 * n + 4).choose (2 * k) : ℚ) - (-1 : ℚ) ^ k *
        ((2 * n).choose k + ((2 * n).choose (k - 2) : ℚ) -
          (8 * (n : ℚ) ^ 2 + 16 * n + 6) * (2 * n).choose (k - 1)) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, one_mul]
    have h := adjacent_choose_le (2 * n) (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at h
    have h' := h.trans (Nat.mul_le_mul_right ((2 * n).choose (k - 1))
      (show 2 * (2 * n) ≤ 8 * n ^ 2 + 16 * n + 6 by omega))
    have hh : ((2 * n).choose k : ℚ) + (2 * n).choose (k - 2) ≤
        (8 * (n : ℚ) ^ 2 + 16 * n + 6) * (2 * n).choose (k - 1) := by exact_mod_cast h'
    have hbig : (0 : ℚ) ≤ (↑((4 * n + 4).choose (2 * k)) : ℚ) := by positivity
    linarith
  · rw [ho.neg_one_pow, neg_one_mul]
    have hk₃ : 3 ≤ k := by obtain ⟨x, hx⟩ := ho; omega
    have hk' : k + 1 ≤ 2 * n := by obtain ⟨x, hx⟩ := ho; omega
    have hbin := (quadratic_le_choose_four n (by omega)).trans
      (choose_four_le_of_bounds (2 * n + 4) (k + 1) (by omega) (by omega))
    have hv : (2 * n).choose (k - 1) * (2 * n + 4).choose (k + 1) ≤
        (4 * n + 4).choose (2 * k) := by
      rw [show 4 * n + 4 = 2 * n + (2 * n + 4) by omega,
        Nat.add_choose_eq (2 * n) (2 * n + 4) (2 * k)]
      exact Finset.single_le_sum (a := (k - 1, k + 1)) (f := fun ij : ℕ × ℕ =>
        (2 * n).choose ij.1 * (2 * n + 4).choose ij.2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_antidiagonal.mpr (show k - 1 + (k + 1) = 2 * k by omega))
    have hh : (8 * (n : ℚ) ^ 2 + 16 * n + 6) * (2 * n).choose (k - 1) ≤
        (((4 * n + 4).choose (2 * k) : ℕ) : ℚ) := by
      have hb := (Nat.mul_le_mul_left ((2 * n).choose (k - 1)) hbin).trans hv
      rw [mul_comm] at hb
      exact_mod_cast hb
    have h0 : (0 : ℚ) ≤ (↑((2 * n).choose k) : ℚ) := by positivity
    have h1 : (0 : ℚ) ≤ (↑((2 * n).choose (k - 2)) : ℚ) := by positivity
    linarith

/-- **$x$-log-concavity of the minuscule polynomials.** Let $N_n$ denote the type-A minuscule
polynomial. For all natural numbers $n$ and $k$, the coefficient of $x^k$ in
$N_n(x)^2 - N_{n+1}(x) N_{n-1}(x)$ is non-negative, where $N_{n-1}$ is read as $N_0$ when $n = 0$.

For $n \le 1$ the polynomial is $0$ since $N_0 = N_1 = 0$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Theorem 14. -/
public theorem minusculePolynomialA_x_logConcave (n k : ℕ) :
    0 ≤ (minusculePolynomialA n ^ 2 -
      minusculePolynomialA (n + 1) * minusculePolynomialA (n - 1)).coeff k := by
  cases n with
  | zero =>
    have h : minusculePolynomialA 0 = 0 := by ext i; simp [coeff_minusculePolynomialA]
    simp [h]
  | succ n =>
    rw [show n + 1 - 1 = n by omega]
    by_cases hk : 2 ≤ k ∧ k ≤ 2 * n
    · exact nonneg_of_mul_nonneg_right
        ((minuscule_turan_coeff n k hk.1).symm ▸ minuscule_turan_nonneg n k hk.1 hk.2)
        (by norm_num : (0 : ℚ) < 32)
    · rw [sq, coeff_sub, coeff_minuscule_mul_eq_zero, coeff_minuscule_mul_eq_zero, sub_self]
      all_goals omega

end MetaMathlibExt
