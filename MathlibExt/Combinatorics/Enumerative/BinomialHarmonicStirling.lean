/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.RStirlingSecond
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Combinatorics.Enumerative.StirlingSecondExpDeriv

/-!
# Binomial power sums with harmonic differences

Expanding powers in falling factorials and differentiating the resulting binomial
convolution gives the Stirling expansion of an alternating binomial–harmonic sum.

## References

* Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
  Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
  pp. 1–16, Theorems 5 and 6.
-/

namespace MetaMathlibExt

open Finset

namespace sum_choose_sub_harmonic_diff_stirling

private theorem choose_reflect (z : ℂ) (k : ℕ) :
    Ring.choose z k = (-1 : ℂ) ^ k * Ring.choose (-z + k - 1) k := by
  simpa only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one] using Ring.choose_neg (-z) k

-- The terms below j vanish. After shifting by j, the remaining sum is Chu–Vandermonde.
private theorem choose_convolution (z : ℂ) (j m : ℕ) :
    ∑ k ∈ range (j + m + 1), (-1 : ℂ) ^ k * Ring.choose z (j + m - k) * (k.choose j : ℂ) =
      (-1) ^ (j + m) * Ring.choose (((j + m : ℕ) : ℂ) - z) m := by
  calc
    _ = (-1 : ℂ) ^ j * Ring.choose (-((j : ℂ) + 1) + z) m := by
      rw [Nat.add_assoc j m 1, sum_range_add, sum_eq_zero (s := range j)
        (fun k hk => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]), zero_add,
        Ring.add_choose_eq m (Commute.all _ _), Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [choose_reflect (-((j : ℂ) + 1)) k,
        show -(-((j : ℂ) + 1)) + k - 1 = ((j + k : ℕ) : ℂ) by push_cast; ring,
        Ring.choose_natCast, ← Nat.choose_symm_add, pow_add, Nat.add_sub_add_left]
      ring
    _ = _ := by
      rw [choose_reflect (-((j : ℂ) + 1) + z) m, pow_add, mul_assoc]
      rw [show -(-((j : ℂ) + 1) + z) + m - 1 = ((j + m : ℕ) : ℂ) - z by push_cast; ring]

private theorem power_expansion (r n k : ℕ) (hk : k ≤ n) :
    (k : ℂ) ^ r = ∑ j ∈ range (min r n + 1),
      ((j.factorial : ℂ) * Nat.stirlingSecond r j) * (k.choose j : ℂ) := by
  have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k r
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm (Nat.stirlingSecond _ _),
    ← mul_assoc] at h
  suffices k ^ r = ∑ j ∈ range (min r n + 1),
      j.factorial * Nat.stirlingSecond r j * k.choose j by exact_mod_cast this
  rw [h]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left r n)))
  intro j hj hmin
  simp only [mem_range] at hj hmin
  simp [Nat.choose_eq_zero_of_lt (show k < j by omega)]

private theorem power_convolution (n r : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 1), ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z (n - k) =
      (-1 : ℂ) ^ n * ∑ j ∈ range (min r n + 1),
        ((j.factorial : ℂ) * Nat.stirlingSecond r j) * Ring.choose (n - z) (n - j) := by
  calc
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (min r n + 1),
          ((j.factorial : ℂ) * Nat.stirlingSecond r j) *
            ((-1 : ℂ) ^ k * Ring.choose z (n - k) * (k.choose j : ℂ)) := by
      apply sum_congr rfl
      intro k hk
      rw [power_expansion r n k (Nat.le_of_lt_succ (mem_range.mp hk)), mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) (min_le_right r n)
      have h := choose_convolution z j (n - j)
      rw [Nat.add_sub_of_le hjn] at h
      rw [← mul_sum, h]
      ring

-- The logarithmic derivative of the falling factorial telescopes by the digamma recurrence.
private theorem choose_hasDerivAt (k : ℕ) (t : ℂ) (ht : ∀ m : ℤ, t ≠ m) :
    HasDerivAt (fun z => Ring.choose z k)
      (Ring.choose t k * (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))) t := by
  induction k with
  | zero => simpa [Ring.choose_zero_right] using (hasDerivAt_const t (1 : ℂ))
  | succ k ih =>
    have step (z : ℂ) :
        Ring.choose z (k + 1) = Ring.choose z k * (z - k) / ((k : ℂ) + 1) := by
      apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k)).mpr
      simpa [nsmul_eq_mul, Nat.choose_succ_self_right, mul_comm] using
        Ring.choose_smul_choose z (Nat.le_succ k)
    have hp (m : ℕ) : t - k ≠ -(m : ℂ) := fun h =>
      ht ((k : ℤ) - m) (by push_cast; linear_combination h)
    have htk : t - k ≠ 0 := by simpa using hp 0
    simp_rw [step]
    apply ((ih.mul ((hasDerivAt_id' t).sub_const (k : ℂ))).div_const ((k : ℂ) + 1)).congr_deriv
    rw [Complex.digamma_apply_add_one _ hp, Nat.cast_succ,
      show t - ((k : ℂ) + 1) + 1 = t - k by ring]
    field_simp
    ring

-- The Gregory–Newton formula in the binomial basis for unit increments.
private theorem finite_newton (k : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (k + 1), (k.choose j : ℂ) *
      ∑ i ∈ range (j + 1), (-1 : ℂ) ^ (j - i) * j.choose i * f i) = f k := by
  simpa [fwdDiff_iter_eq_sum_shift, nsmul_eq_mul, zsmul_eq_mul] using
    (shift_eq_sum_fwdDiff_iter 1 f k 0).symm

private noncomputable def shiftedCoeff (n r j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * j.factorial * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ)

private theorem shiftedCoeff_zero {n r j : ℕ} (hjn : j ≤ n) (hrj : r < j) :
    shiftedCoeff n r j = 0 := by
  have h := rStirlingSecond_add_add r j (n - j)
  rw [Nat.add_sub_of_le hjn] at h
  rw [shiftedCoeff, h, sum_eq_zero (fun i _ => by
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : r - i < j)]
    simp)]
  simp

private theorem shiftedCoeff_difference {n r j : ℕ} (hjn : j ≤ n) :
    (∑ i ∈ range (j + 1), (-1 : ℂ) ^ (j - i) * (j.choose i : ℂ) * ((n - i : ℕ) : ℂ) ^ r) =
      shiftedCoeff n r j := by
  calc
    _ = ∑ p ∈ range (j + 1), (-1 : ℂ) ^ p * (j.choose p : ℂ) * ((n - j + p : ℕ) : ℂ) ^ r := by
      rw [← sum_range_reflect (n := j + 1), Nat.add_sub_cancel]
      apply sum_congr rfl
      intro p hp
      have hpj := Nat.le_of_lt_succ (mem_range.mp hp)
      rw [show j - (j - p) = p by omega, Nat.choose_symm hpj,
        show n - (j - p) = n - j + p by omega]
    _ = _ := by
      have he := (iteratedDeriv_one_sub_exp_pow j r (n - j)).2.2
      rw [Nat.add_sub_of_le hjn] at he
      have hc := congrArg (fun t : ℝ => (t : ℂ)) he
      push_cast at hc
      simpa only [Nat.cast_add, shiftedCoeff] using hc

private theorem shifted_power_expansion {n r k : ℕ} (hk : k ≤ n) :
    ((n : ℂ) - k) ^ r = ∑ j ∈ range (min r n + 1), shiftedCoeff n r j * (k.choose j : ℂ) := by
  rw [← Nat.cast_sub hk]
  have hn := finite_newton k (fun i => ((n - i : ℕ) : ℂ) ^ r)
  calc
    _ = ∑ j ∈ range (k + 1), shiftedCoeff n r j * (k.choose j : ℂ) := by
      rw [← hn]
      apply sum_congr rfl
      intro j hj
      rw [shiftedCoeff_difference ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk), mul_comm]
    _ = ∑ j ∈ range (n + 1), shiftedCoeff n r j * (k.choose j : ℂ) := by
      apply sum_subset (range_mono (Nat.succ_le_succ hk))
      intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]
    _ = _ := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right r n)))
      intro j hj hmin
      simp only [mem_range, not_lt] at hj hmin
      simp [shiftedCoeff_zero (by omega : j ≤ n) (by omega : r < j)]

-- Reflect the index, expand the reflected power in the Newton basis, and
-- apply the same binomial convolution to each basis element.
private theorem reflected_power_convolution (n r : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 1), ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z k =
      ∑ j ∈ range (min r n + 1), shiftedCoeff n r j * Ring.choose ((n : ℂ) - z) (n - j) := by
  have hsign (k : ℕ) (hk : k ≤ n) : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
    rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
    norm_num
  have hcancel : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    _ = (-1 : ℂ) ^ n * ∑ k ∈ range (n + 1),
          ((n : ℂ) - k) ^ r * ((-1 : ℂ) ^ k * Ring.choose z (n - k)) := by
      rw [← sum_range_reflect (n := n + 1), Nat.add_sub_cancel, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [hsign k h, Nat.cast_sub h]
      ring
    _ = (-1 : ℂ) ^ n * ∑ j ∈ range (min r n + 1),
          shiftedCoeff n r j * ((-1 : ℂ) ^ n * Ring.choose ((n : ℂ) - z) (n - j)) := by
      congr 1
      calc
        _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (min r n + 1),
              shiftedCoeff n r j * ((-1 : ℂ) ^ k * Ring.choose z (n - k) * (k.choose j : ℂ)) := by
          apply sum_congr rfl
          intro k hk
          rw [shifted_power_expansion (Nat.le_of_lt_succ (mem_range.mp hk)), sum_mul]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro j hj
          have hjn : j ≤ n := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_right r n)
          have h := choose_convolution z j (n - j)
          rw [Nat.add_sub_of_le hjn] at h
          rw [← mul_sum, h]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      calc
        _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
              (shiftedCoeff n r j * Ring.choose ((n : ℂ) - z) (n - j)) := by ring
        _ = _ := by rw [hcancel, one_mul]

end sum_choose_sub_harmonic_diff_stirling

open sum_choose_sub_harmonic_diff_stirling in
/-- **Power sums of $\binom{t}{n-k}(H_t - H_{t-n+k})$ in Stirling form.** Let $t$ be a complex
number that is not an integer. For complex $x$ write $\binom{x}{k} = x(x-1)\cdots(x-k+1)/k!$,
and write $H_x = \psi(x+1) + \gamma$, where $\psi$ is the digamma function and $\gamma$ is the
Euler–Mascheroni constant (only differences $H_x - H_y = \psi(x+1) - \psi(y+1)$ occur below).
Let ${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$
and $r$ (with $0^0 = 1$),
$$\sum_{k=0}^{n} (-1)^k \binom{t}{n-k} k^r (H_t - H_{t-n+k}) =
(-1)^n \sum_{k=0}^{\min(r,n)} k! {r \brace k} \binom{n-t}{n-k} (H_{k-t} - H_{n-t}).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 5 (`integers-2026-A109-thm-5`). -/
public theorem sum_choose_sub_harmonic_diff_stirling (n r : ℕ) (t : ℂ)
    (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r *
          (Complex.digamma (t + 1) - Complex.digamma (t - n + k + 1)) =
      (-1) ^ n * ∑ k ∈ range (min r n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose ((n : ℂ) - t) (n - k) *
          (Complex.digamma (k - t + 1) - Complex.digamma (n - t + 1)) := by
  have left (k : ℕ) (hk : k ∈ range (n + 1)) :
      HasDerivAt (fun z : ℂ => ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z (n - k))
        ((-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r *
          (Complex.digamma (t + 1) - Complex.digamma (t - n + k + 1))) t := by
    apply ((choose_hasDerivAt (n - k) t ht).const_mul _).congr_deriv
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk)), sub_sub_eq_add_sub]
    ring_nf
  have ht' (m : ℤ) : (n : ℂ) - t ≠ m := fun h =>
    ht ((n : ℤ) - m) (by push_cast; linear_combination -h)
  have right (k : ℕ) (hk : k ∈ range (min r n + 1)) :
      HasDerivAt (fun z : ℂ =>
          ((k.factorial : ℂ) * Nat.stirlingSecond r k) * Ring.choose (n - z) (n - k))
        ((k.factorial : ℂ) * Nat.stirlingSecond r k * Ring.choose ((n : ℂ) - t) (n - k) *
          (Complex.digamma (k - t + 1) - Complex.digamma (n - t + 1))) t := by
    have hkn := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
    have h := (choose_hasDerivAt (n - k) (n - t) ht').comp t
      ((hasDerivAt_id' t).const_sub (n : ℂ))
    apply (h.const_mul _).congr_deriv
    rw [Nat.cast_sub hkn, show (n : ℂ) - t - (n - k) = k - t by ring]
    ring
  have h := HasDerivAt.fun_sum left
  simp_rw [power_convolution] at h
  exact h.unique ((HasDerivAt.fun_sum right).const_mul _)

/-- **Power sums of $\binom{n-t}{n-k}(H_{k-t} - H_{n-t})$ in Stirling form.** Let $t$ be a
complex number that is not an integer. For complex $x$ write
$\binom{x}{k} = x(x-1)\cdots(x-k+1)/k!$, and write $H_x = \psi(x+1) + \gamma$, where $\psi$ is
the digamma function and $\gamma$ is the Euler–Mascheroni constant (only differences
$H_x - H_y = \psi(x+1) - \psi(y+1)$ occur below). Let ${r \brace k}$ denote the Stirling numbers
of the second kind. For all natural numbers $n$ and $r$ (with $0^0 = 1$),
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n-t}{n-k} k^r (H_{k-t} - H_{n-t}) =
\sum_{k=0}^{\min(r,n)} k! {r \brace k} \binom{t}{n-k} (H_t - H_{t-n+k}).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 6 (`integers-2026-A109-thm-6`). -/
public theorem sum_choose_sub_harmonic_diff_stirling_dual (n r : ℕ) (t : ℂ)
    (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ (n - k) * Ring.choose ((n : ℂ) - t) (n - k) * (k : ℂ) ^ r *
          (Complex.digamma (k - t + 1) - Complex.digamma (n - t + 1)) =
      ∑ k ∈ range (min r n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose t (n - k) *
          (Complex.digamma (t + 1) - Complex.digamma (t - n + k + 1)) := by
  have ht' (m : ℤ) : (n : ℂ) - t ≠ m := fun h =>
    ht ((n : ℤ) - m) (by push_cast; linear_combination -h)
  have h := congrArg ((-1 : ℂ) ^ n * ·) (sum_choose_sub_harmonic_diff_stirling n r (n - t) ht')
  have hcancel : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [mul_sum, ← mul_assoc, hcancel, one_mul, sub_sub_cancel] at h
  -- Reflecting the parameter also reverses both digamma differences.
  apply neg_injective
  rw [← sum_neg_distrib, ← sum_neg_distrib]
  convert h using 1
  · apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
      rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
      norm_num
    rw [show (n : ℂ) - t - n + k + 1 = k - t + 1 by ring,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, hsign]
    ring
  · apply sum_congr rfl
    intro k _
    rw [show (k : ℂ) - (n - t) + 1 = t - n + k + 1 by ring]
    ring

/-- **Power sums of $\binom{t}{k}(H_t - H_{t-k})$ for exponents up to three.** Let $n$ be a
natural number and $t$ a complex number that is not an integer. For complex $x$ write
$\binom{x}{k} = x(x-1)\cdots(x-k+1)/k!$, and write $H_x = \psi(x+1) + \gamma$, where $\psi$ is
the digamma function and $\gamma$ is the Euler–Mascheroni constant (only differences
$H_x - H_y = \psi(x+1) - \psi(y+1)$ occur below). For natural $r$ let
$L_r = \sum_{k=0}^{n} (-1)^k k^r \binom{t}{k} (H_t - H_{t-k})$ (with $0^0 = 1$), and for natural
$j$ let $A_j = \binom{n-t}{n-j} (H_{j-t} - H_{n-t})$ if $j \le n$ and $A_j = 0$ if $j > n$. Then
$L_0 = A_0$, $L_1 = -A_1 + n A_0$, $L_2 = 2 A_2 - (2n-1) A_1 + n^2 A_0$ and
$L_3 = -6 A_3 + 6(n-1) A_2 - (3n^2 - 3n + 1) A_1 + n^3 A_0$.

These are the cases $r = 0, 1, 2, 3$ of the paper's Theorem 4.

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 1 (`integers-2026-A109-prop-1`). -/
public theorem sum_choose_harmonic_diff_pow_le_three (n : ℕ) (t : ℂ)
    (ht : ∀ m : ℤ, t ≠ m) :
    let L : ℕ → ℂ := fun r => ∑ k ∈ range (n + 1),
      (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
        (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))
    let A : ℕ → ℂ := fun j => if n < j then 0 else Ring.choose ((n : ℂ) - t) (n - j) *
      (Complex.digamma (j - t + 1) - Complex.digamma (n - t + 1))
    L 0 = A 0 ∧ L 1 = -A 1 + n * A 0 ∧ L 2 = 2 * A 2 - (2 * n - 1) * A 1 + n ^ 2 * A 0 ∧
      L 3 = -6 * A 3 + 6 * (n - 1) * A 2 - (3 * n ^ 2 - 3 * n + 1) * A 1 + n ^ 3 * A 0 := by
  dsimp only
  -- Work with the reflected index, absorbing the sign introduced by reflection.
  let weight (k : ℕ) : ℂ := (-1) ^ n * (-1) ^ k * Ring.choose t (n - k) *
    (Complex.digamma (t + 1) - Complex.digamma (t - n + k + 1))
  let moment (r : ℕ) : ℂ := ∑ k ∈ range (n + 1), (k : ℂ) ^ r * weight k
  let L (r : ℕ) : ℂ := ∑ k ∈ range (n + 1),
    (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
      (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))
  let A (j : ℕ) : ℂ := if n < j then 0 else Ring.choose ((n : ℂ) - t) (n - j) *
    (Complex.digamma (j - t + 1) - Complex.digamma (n - t + 1))
  change L 0 = A 0 ∧ L 1 = -A 1 + n * A 0 ∧
    L 2 = 2 * A 2 - (2 * n - 1) * A 1 + n ^ 2 * A 0 ∧
    L 3 = -6 * A 3 + 6 * (n - 1) * A 2 - (3 * n ^ 2 - 3 * n + 1) * A 1 + n ^ 3 * A 0
  have hreflect (r : ℕ) : L r = ∑ k ∈ range (n + 1), ((n : ℂ) - k) ^ r * weight k := by
    dsimp only [L]
    rw [← sum_range_reflect (n := n + 1), Nat.add_sub_cancel]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsign : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
      rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
      norm_num
    dsimp only [weight]
    rw [hsign, Nat.cast_sub hkn, show t - ((n : ℂ) - k) + 1 = t - n + k + 1 by ring]
    ring
  have hcancel : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  -- Zero extension accounts for all boundary cases n < 3 in the same calculation.
  have hmom (r : ℕ) : moment r = ∑ j ∈ range (r + 1),
      (j.factorial : ℂ) * (Nat.stirlingSecond r j : ℂ) * A j := by
    calc
      _ = (-1 : ℂ) ^ n * ∑ k ∈ range (n + 1),
          (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r *
            (Complex.digamma (t + 1) - Complex.digamma (t - n + k + 1)) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by dsimp only [weight]; ring
      _ = ∑ j ∈ range (min r n + 1),
          (j.factorial : ℂ) * (Nat.stirlingSecond r j : ℂ) * A j := by
        rw [sum_choose_sub_harmonic_diff_stirling n r t ht, ← mul_assoc, hcancel, one_mul]
        apply sum_congr rfl
        intro j hj
        have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) (min_le_right r n)
        simp [A, not_lt_of_ge hjn, mul_assoc]
      _ = _ := by
        apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left r n)))
        intro j hj hmin
        simp only [mem_range] at hj hmin
        simp [A, show n < j by omega]
  have h0 : moment 0 = A 0 := by rw [hmom]; norm_num [sum_range_succ, Nat.stirlingSecond]
  have h1 : moment 1 = A 1 := by rw [hmom]; norm_num [sum_range_succ, Nat.stirlingSecond]
  have h2 : moment 2 = A 1 + 2 * A 2 := by
    rw [hmom]; norm_num [sum_range_succ, Nat.stirlingSecond]
  have h3 : moment 3 = A 1 + 6 * A 2 + 6 * A 3 := by
    rw [hmom]; norm_num [sum_range_succ, Nat.stirlingSecond]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hreflect]
    exact h0
  · calc
      L 1 = (n : ℂ) * moment 0 - moment 1 := by
        rw [hreflect]
        simp only [moment, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h0, h1]; ring
  · calc
      L 2 = (n : ℂ) ^ 2 * moment 0 - 2 * n * moment 1 + moment 2 := by
        rw [hreflect]
        simp only [moment, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h0, h1, h2]; ring
  · calc
      L 3 = (n : ℂ) ^ 3 * moment 0 - 3 * n ^ 2 * moment 1 + 3 * n * moment 2 - moment 3 := by
        rw [hreflect]
        simp only [moment, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h0, h1, h2, h3]; ring

open sum_choose_sub_harmonic_diff_stirling in
/-- **Power sums of $\binom{t}{k}(H_t - H_{t-k})$ in r-Stirling form.** Let $t$ be a complex
number that is not an integer. For complex $x$ write $\binom{x}{k} = x(x-1)\cdots(x-k+1)/k!$,
and write $H_x = \psi(x+1) + \gamma$, where $\psi$ is the digamma function and $\gamma$ is the
Euler–Mascheroni constant (only differences $H_x - H_y = \psi(x+1) - \psi(y+1)$ occur below).
Let ${a \brace b}_c$ denote the r-Stirling numbers of the second kind. For all natural numbers
$n$ and $r$ (with $0^0 = 1$),
$$\sum_{k=0}^{n} (-1)^k k^r \binom{t}{k} (H_t - H_{t-k}) =
\sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k} \binom{n-t}{n-k} (H_{k-t} - H_{n-t}).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 4 (`integers-2026-A109-thm-4`). -/
public theorem sum_choose_harmonic_diff_rStirling (n r : ℕ) (t : ℂ)
    (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
          (Complex.digamma (t + 1) - Complex.digamma (t - k + 1)) =
      ∑ k ∈ range (min r n + 1),
        (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) *
          Ring.choose ((n : ℂ) - t) (n - k) *
            (Complex.digamma (k - t + 1) - Complex.digamma (n - t + 1)) := by
  have left (k : ℕ) (_hk : k ∈ range (n + 1)) :
      HasDerivAt (fun z : ℂ => ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z k)
        ((-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
          (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))) t := by
    apply ((choose_hasDerivAt k t ht).const_mul _).congr_deriv
    ring
  have ht' (m : ℤ) : (n : ℂ) - t ≠ m := fun h =>
    ht ((n : ℤ) - m) (by push_cast; linear_combination -h)
  have right (j : ℕ) (hj : j ∈ range (min r n + 1)) :
      HasDerivAt (fun z : ℂ => shiftedCoeff n r j * Ring.choose (n - z) (n - j))
        (shiftedCoeff n r j * Ring.choose ((n : ℂ) - t) (n - j) *
          (Complex.digamma (j - t + 1) - Complex.digamma (n - t + 1))) t := by
    have hjn : j ≤ n := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_right r n)
    have h := (choose_hasDerivAt (n - j) (n - t) ht').comp t
      ((hasDerivAt_id' t).const_sub (n : ℂ))
    apply (h.const_mul _).congr_deriv
    rw [Nat.cast_sub hjn, show (n : ℂ) - t - (n - j) = j - t by ring]
    ring
  have h := HasDerivAt.fun_sum left
  simp_rw [reflected_power_convolution] at h
  simpa only [shiftedCoeff, mul_assoc] using h.unique (HasDerivAt.fun_sum right)

end MetaMathlibExt
