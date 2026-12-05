/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
public import MathlibExt.Combinatorics.Enumerative.RStirlingSecond
public import MathlibExt.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Combinatorics.Enumerative.StirlingSecondExpDeriv

/-!
# Binomial power sums with harmonic differences

Expanding powers in falling factorials and differentiating the resulting binomial
convolution gives the Stirling expansion of an alternating binomial–harmonic sum.
Specializing `sum_choose_harmonic_diff_rStirling` at a negative half-integer gives
`centralBinomPowSum_oddHarmonic_eq_rStirling`.

## References

* Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
  Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
  pp. 1–16, Theorems 4–6 and Propositions 2 and 4. For Proposition 6 (p. 14), set
  $t=-1/2$ in equation (21), the dual identity of Theorem 6. Proposition 7 (p. 15)
  takes $t=1/2$ instead. The term $k=n$ has equal digamma arguments, and the terms $k>n$
  are already absent from the dual identity because their binomial lower index is negative.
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

namespace sum_four_pow_centralBinom_oddHarmonic_eq_stirling

open Complex

-- Compare the diagonal half-integer coefficient and the central binomial coefficient
-- by their successive ratios, keeping the powers of four on the binomial side.
private theorem choose_half_diagonal_scaled (n : ℕ) :
    (4 : ℂ) ^ n * Ring.choose ((n : ℂ) + 1 / 2) n =
      (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hchoose := Ring.choose_smul_choose ((n : ℂ) + 1 / 2 + 1)
      (show 1 ≤ n + 1 by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right,
      Nat.add_sub_cancel, Nat.cast_zero, zero_add, add_sub_cancel_right] at hchoose
    have hcentral : ((n : ℂ) + 1) * ((n + 1).centralBinom : ℂ) =
        2 * (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply mul_left_cancel₀ (a := (n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n)
    push_cast
    rw [pow_succ, show (n : ℂ) + 1 + 1 / 2 = (n : ℂ) + 1 / 2 + 1 by ring]
    linear_combination 4 ^ n * 4 * hchoose + (4 * ((n : ℂ) + 1 / 2 + 1)) * ih -
      (2 * ((n : ℂ) + 1) + 1) * hcentral

-- Split off k factors from the diagonal coefficient to obtain the right-hand binomial.
private theorem choose_add_half_scaled (n k : ℕ) (hk : k ≤ n) :
    (4 : ℂ) ^ n * Ring.choose ((n : ℂ) + 1 / 2) (n - k) =
      (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) *
        (4 ^ k / (2 * (k : ℂ) + 1) * (n.choose k : ℂ) / (k.centralBinom : ℂ)) := by
  have h := Ring.choose_smul_choose ((n : ℂ) + 1 / 2) (Nat.sub_le n k)
  rw [nsmul_eq_mul, Nat.choose_symm hk, Nat.sub_sub_self hk,
    Nat.cast_sub hk, show (n : ℂ) + 1 / 2 - ((n : ℂ) - k) = k + 1 / 2 by ring] at h
  have hd : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
  have hc : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  calc
    _ = ((2 * (n : ℂ) + 1) * n.centralBinom * 4 ^ k * (n.choose k : ℂ)) /
        ((2 * (k : ℂ) + 1) * k.centralBinom) := by
      apply (eq_div_iff (mul_ne_zero hd hc)).2
      rw [← choose_half_diagonal_scaled k, ← choose_half_diagonal_scaled n]
      linear_combination -((4 : ℂ) ^ n * 4 ^ k) * h
    _ = _ := by rw [← div_div]; simp only [div_eq_mul_inv]; ring

-- Dropping the first or last factor of the same falling product relates the two diagonals.
private theorem choose_neg_half_scaled (n : ℕ) :
    (4 : ℂ) ^ n * Ring.choose (- (1 / 2) : ℂ) n = (-1) ^ n * (n.centralBinom : ℂ) := by
  have h₁ := Ring.choose_smul_choose ((n : ℂ) + 1 / 2) (Nat.le_succ n)
  have h₂ := Ring.choose_smul_choose ((n : ℂ) + 1 / 2) (show 1 ≤ n + 1 by omega)
  simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ,
    show n.succ - n = 1 by omega, Ring.choose_one_right] at h₁
  rw [show (n : ℂ) + 1 / 2 - n = 1 / 2 by ring] at h₁
  simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Nat.cast_zero, zero_add,
    Ring.choose_one_right, Nat.add_sub_cancel] at h₂
  have hdiag : (4 : ℂ) ^ n * Ring.choose ((1 : ℂ) / 2 + n - 1) n = n.centralBinom := by
    apply mul_left_cancel₀ (a := 2 * (n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero (2 * n))
    rw [show (1 : ℂ) / 2 + n - 1 = (n : ℂ) + 1 / 2 - 1 by ring]
    linear_combination 2 * (4 : ℂ) ^ n * (h₁ - h₂) + choose_half_diagonal_scaled n
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one, mul_left_comm, hdiag]

private theorem half_ne_int (m : ℤ) : (1 / 2 : ℂ) ≠ m := by
  intro h
  have hr := congrArg re h
  norm_num at hr
  have hz : (2 : ℤ) * m = 1 := by
    exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
  omega

private theorem digamma_half_add_one (m : ℤ) :
    digamma (1 / 2 + (m : ℂ) + 1) = digamma (1 / 2 + (m : ℂ)) + (1 / 2 + (m : ℂ))⁻¹ := by
  apply digamma_apply_add_one
  intro j hj
  exact half_ne_int (-(j : ℤ) - m) (by push_cast; linear_combination hj)

private theorem digamma_half_sub (n : ℕ) :
    digamma (1 / 2) - digamma (1 / 2 - (n : ℂ)) = -2 * (oddHarmonic n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := digamma_half_add_one (-((n : ℤ) + 1))
    push_cast at h
    simp only [← sub_eq_add_neg] at h
    rw [show (1 / 2 - ((n : ℂ) + 1) + 1) = 1 / 2 - n by ring] at h
    rw [Nat.cast_succ, oddHarmonic_succ]
    push_cast
    have hrecip : (1 / 2 - ((n : ℂ) + 1))⁻¹ = -2 * (1 / (2 * (n : ℂ) + 1)) := by
      rw [show (1 : ℂ) / 2 - (n + 1) = -(2 * n + 1) / 2 by ring, inv_div, div_neg]
      ring
    rw [hrecip] at h
    linear_combination ih + h

private theorem digamma_half_add (n : ℕ) :
    digamma (1 / 2 + (n : ℂ)) - digamma (1 / 2) = 2 * (oddHarmonic n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := digamma_half_add_one (n : ℤ)
    simp only [Int.cast_natCast] at h
    rw [Nat.cast_succ, ← add_assoc, oddHarmonic_succ]
    push_cast
    have hrecip : (1 / 2 + (n : ℂ))⁻¹ = 2 * (1 / (2 * (n : ℂ) + 1)) := by
      rw [show (1 : ℂ) / 2 + n = (2 * n + 1) / 2 by ring, inv_div]
      ring
    rw [hrecip] at h
    linear_combination ih + h

-- Reflect the negative-half coefficient to the diagonal n - 1/2.
private theorem choose_sub_half_diagonal_scaled (n : ℕ) :
    (4 : ℂ) ^ n * Ring.choose ((n : ℂ) - 1 / 2) n = (n.centralBinom : ℂ) := by
  have h := choose_neg_half_scaled n
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one,
    show (1 : ℂ) / 2 + n - 1 = (n : ℂ) - 1 / 2 by ring] at h
  apply mul_left_cancel₀ (a := (-1 : ℂ) ^ n) (pow_ne_zero _ (by norm_num))
  linear_combination h

private theorem choose_sub_half_scaled (n k : ℕ) (hk : k ≤ n) :
    (4 : ℂ) ^ n * Ring.choose ((n : ℂ) - 1 / 2) (n - k) =
      (n.centralBinom : ℂ) * (n.choose k : ℂ) * 4 ^ k / (k.centralBinom : ℂ) := by
  have h := Ring.choose_smul_choose ((n : ℂ) - 1 / 2) (Nat.sub_le n k)
  rw [nsmul_eq_mul, Nat.choose_symm hk, Nat.sub_sub_self hk, Nat.cast_sub hk,
    show (n : ℂ) - 1 / 2 - ((n : ℂ) - k) = k - 1 / 2 by ring] at h
  apply (eq_div_iff (by exact_mod_cast Nat.centralBinom_ne_zero k)).2
  rw [← choose_sub_half_diagonal_scaled k, ← choose_sub_half_diagonal_scaled n]
  linear_combination -((4 : ℂ) ^ n * 4 ^ k) * h

-- Split off the factor 1/2, then use the negative-half coefficient on the remaining factors.
private theorem choose_pos_half_succ_scaled (d : ℕ) :
    (4 : ℂ) ^ (d + 1) * Ring.choose (1 / 2 : ℂ) (d + 1) =
      (-1) ^ d * ((d + 1).centralBinom : ℂ) / (2 * (d : ℂ) + 1) := by
  have h := Ring.choose_smul_choose (1 / 2 : ℂ) (show 1 ≤ d + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right,
    Nat.cast_zero, zero_add, Nat.add_sub_cancel] at h
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring] at h
  have hc : ((d : ℂ) + 1) * ((d + 1).centralBinom : ℂ) =
      2 * (2 * (d : ℂ) + 1) * (d.centralBinom : ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ d
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero (2 * d))).2
  apply mul_left_cancel₀ (a := (d : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero d)
  rw [pow_succ]
  linear_combination (4 ^ d * 4 * (2 * (d : ℂ) + 1)) * h +
    (2 * (2 * (d : ℂ) + 1)) * choose_neg_half_scaled d - (-1 : ℂ) ^ d * hc

end sum_four_pow_centralBinom_oddHarmonic_eq_stirling

open sum_four_pow_centralBinom_oddHarmonic_eq_stirling in
/-- **Power-weighted convolution of $4^k$ with $\binom{2m}{m} O_m$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n} 4^k \binom{2(n-k)}{n-k} k^r O_{n-k} =
(2n+1) \binom{2n}{n} \sum_{k=0}^{r} \frac{4^k\, k!}{(2k+1) \binom{2k}{k}} {r \brace k}
\binom{n}{k} (O_{n+1} - O_{k+1}).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 4 (`integers-2026-A109-prop-4`). -/
public theorem sum_four_pow_centralBinom_oddHarmonic_eq_stirling (n r : ℕ) :
    ∑ k ∈ range (n + 1), 4 ^ k * ((n - k).centralBinom : ℚ) * (k : ℚ) ^ r * oddHarmonic (n - k) =
      (2 * n + 1) * (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1),
        4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) /
          (k.centralBinom : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) := by
  let f (k : ℕ) : ℚ :=
    4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) /
      (k.centralBinom : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1))
  have hsum : ∑ k ∈ range (min r n + 1), f k = ∑ k ∈ range (r + 1), f k := by
    apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left r n)))
    intro k hk hmin
    simp only [mem_range] at hk hmin
    simp [f, Nat.choose_eq_zero_of_lt (show n < k by omega)]
  change _ = (2 * n + 1) * (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1), f k
  rw [← hsum]
  apply Rat.cast_injective (α := ℂ)
  dsimp only [f]
  push_cast
  have ht (m : ℤ) : (-(1 / 2) : ℂ) ≠ m := fun h =>
    half_ne_int (-m) (by rw [Int.cast_neg, ← h, neg_neg])
  have h := congrArg ((4 : ℂ) ^ n * ·) (sum_choose_sub_harmonic_diff_stirling n r (-(1 / 2)) ht)
  let s : ℂ := (-1) ^ n * (-2)
  apply mul_left_cancel₀ (a := s) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))
  calc
    _ = _ := ?_
    _ = _ := h
    _ = _ := ?_
  · simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsign : (-1 : ℂ) ^ k * (-1) ^ (n - k) = (-1) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hfour : (4 : ℂ) ^ n = 4 ^ k * 4 ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hdiff : Complex.digamma (-(1 / 2) + 1) - Complex.digamma (-(1 / 2) - n + k + 1) =
        -2 * (oddHarmonic (n - k) : ℂ) := by
      rw [show (-(1 / 2) + 1 : ℂ) = 1 / 2 by norm_num,
        show (-(1 / 2) - n + k + 1 : ℂ) = 1 / 2 - ((n - k : ℕ) : ℂ) by
          rw [Nat.cast_sub hkn]; ring, digamma_half_sub]
    dsimp only [s]
    rw [hdiff, hfour, ← hsign]
    calc
      _ = ((4 : ℂ) ^ k * (-1) ^ k * (k : ℂ) ^ r * (-2 * (oddHarmonic (n - k) : ℂ))) *
          ((-1) ^ (n - k) * ((n - k).centralBinom : ℂ)) := by ring
      _ = _ := by rw [← choose_neg_half_scaled]; ring
  · simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_right r n)
    have hdiff : Complex.digamma (k - (-(1 / 2)) + 1) - Complex.digamma (n - (-(1 / 2)) + 1) =
        -2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)) := by
      have hn := digamma_half_add (n + 1)
      have hk' := digamma_half_add (k + 1)
      push_cast at hn hk'
      rw [show (k - (-(1 / 2)) + 1 : ℂ) = 1 / 2 + ((k : ℂ) + 1) by ring,
        show (n - (-(1 / 2)) + 1 : ℂ) = 1 / 2 + ((n : ℂ) + 1) by ring]
      linear_combination hk' - hn
    rw [hdiff, sub_neg_eq_add]
    calc
      _ = ((-1 : ℂ) ^ n * k.factorial * (Nat.stirlingSecond r k : ℂ) *
          (-2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)))) *
          ((4 : ℂ) ^ n * Ring.choose ((n : ℂ) + 1 / 2) (n - k)) := by ring
      _ = _ := by rw [choose_add_half_scaled n k hkn]; dsimp [s]; ring

open sum_four_pow_centralBinom_oddHarmonic_eq_stirling in
/-- **Alternating reciprocal central binomial sum with $O_{n+1} - O_{k+1}$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n} \frac{(-1)^k}{2k+1} \binom{n}{k} \frac{4^k}{\binom{2k}{k}} k^r
(O_{n+1} - O_{k+1}) =
\frac{1}{(2n+1)\binom{2n}{n}} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r \brace k} 4^k
\binom{2(n-k)}{n-k} O_{n-k}.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 6 (`integers-2026-A109-prop-6`). -/
public theorem sum_alternating_inv_centralBinom_oddHarmonic_eq_stirling (n r : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * 4 ^ k /
        (k.centralBinom : ℚ) * (k : ℚ) ^ r * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) =
      1 / ((2 * n + 1) * (n.centralBinom : ℚ)) * ∑ k ∈ range (min r n + 1),
        (-1) ^ k * k.factorial * (Nat.stirlingSecond r k : ℚ) * 4 ^ k *
          ((n - k).centralBinom : ℚ) * oddHarmonic (n - k) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  let d : ℂ := (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ)
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (2 * n))
    (by exact_mod_cast Nat.centralBinom_ne_zero n)
  have hscale : (-2 * d) * (1 / d) = (-2 : ℂ) := by field_simp
  have ht (m : ℤ) : (-(1 / 2) : ℂ) ≠ m := fun h =>
    half_ne_int (-m) (by rw [Int.cast_neg, ← h, neg_neg])
  have hsign (k : ℕ) (hk : k ≤ n) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1) ^ k := by
    rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]
    norm_num
  have h := congrArg (fun z : ℂ => (-1) ^ n * 4 ^ n * z)
    (sum_choose_sub_harmonic_diff_stirling_dual n r (-(1 / 2)) ht)
  apply mul_left_cancel₀ (a := (-2 : ℂ) * d) (mul_ne_zero (by norm_num) hd)
  calc
    _ = _ := ?_
    _ = _ := h
    _ = _ := ?_
  · simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hdiff : Complex.digamma (k - (-(1 / 2)) + 1) - Complex.digamma (n - (-(1 / 2)) + 1) =
        -2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)) := by
      have hn := digamma_half_add (n + 1)
      have hk' := digamma_half_add (k + 1)
      push_cast at hn hk'
      rw [show (k - (-(1 / 2)) + 1 : ℂ) = 1 / 2 + ((k : ℂ) + 1) by ring,
        show (n - (-(1 / 2)) + 1 : ℂ) = 1 / 2 + ((n : ℂ) + 1) by ring]
      linear_combination hk' - hn
    rw [hdiff, sub_neg_eq_add]
    symm
    calc
      _ = ((-1 : ℂ) ^ n * (-1) ^ (n - k)) *
          ((4 : ℂ) ^ n * Ring.choose ((n : ℂ) + 1 / 2) (n - k)) * (k : ℂ) ^ r *
          (-2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ))) := by ring
      _ = _ := by rw [hsign k hkn, choose_add_half_scaled n k hkn]; dsimp only [d]; ring
  · rw [← mul_assoc (-2 * d), hscale]
    simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_right r n)
    have hfour : (4 : ℂ) ^ n = 4 ^ k * 4 ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hdiff : Complex.digamma (-(1 / 2) + 1) - Complex.digamma (-(1 / 2) - n + k + 1) =
        -2 * (oddHarmonic (n - k) : ℂ) := by
      rw [show (-(1 / 2) + 1 : ℂ) = 1 / 2 by norm_num,
        show (-(1 / 2) - n + k + 1 : ℂ) = 1 / 2 - ((n - k : ℕ) : ℂ) by
          rw [Nat.cast_sub hkn]; ring, digamma_half_sub]
    rw [hdiff, hfour]
    calc
      _ = ((-1 : ℂ) ^ n * (4 : ℂ) ^ k * k.factorial * (Nat.stirlingSecond r k : ℂ)) *
          ((4 : ℂ) ^ (n - k) * Ring.choose (-(1 / 2)) (n - k)) *
          (-2 * (oddHarmonic (n - k) : ℂ)) := by ring
      _ = _ := by rw [choose_neg_half_scaled, ← hsign k hkn]; ring

open sum_four_pow_centralBinom_oddHarmonic_eq_stirling in
/-- **Alternating reciprocal central binomial sum with $O_n - O_k$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{4^k}{\binom{2k}{k}} k^r (O_n - O_k) =
\frac{1}{\binom{2n}{n}} \sum_{k=0}^{\min(r,\, n-1)} \frac{(-1)^k}{2(n-k)-1}\, k! {r \brace k}
4^k \binom{2(n-k)}{n-k} (1 - O_{n-k-1}),$$
where the right-hand sum is empty when $n = 0$.

The paper's right-hand sum runs over all $k \le r$; its term $k = n$ vanishes there because
$1 - O_{-1} = 0$, so it is dropped here.

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 7 (`integers-2026-A109-prop-7`). -/
public theorem sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling (n r : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℚ) * 4 ^ k / (k.centralBinom : ℚ) *
        (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k) =
      1 / (n.centralBinom : ℚ) * ∑ k ∈ range (min (r + 1) n),
        (-1) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
          4 ^ k * ((n - k).centralBinom : ℚ) * (1 - oddHarmonic (n - k - 1)) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  let c : ℂ := n.centralBinom
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast Nat.centralBinom_ne_zero n
  have hscale : (-2 * c) * (1 / c) = (-2 : ℂ) := by field_simp
  let F (k : ℕ) : ℂ :=
    (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (1 / 2 : ℂ) (n - k) *
      (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - n + k + 1))
  have hcut : ∑ k ∈ range (min (r + 1) n), F k = ∑ k ∈ range (min r n + 1), F k := by
    apply sum_subset (range_mono (by omega))
    intro k hk hsmall
    simp only [mem_range] at hk hsmall
    have hkn : k = n := by omega
    subst k
    dsimp only [F]
    rw [show (1 / 2 : ℂ) - n + n + 1 = 1 / 2 + 1 by ring, sub_self, mul_zero]
  have h₀ := sum_choose_sub_harmonic_diff_stirling_dual n r (1 / 2) half_ne_int
  change _ = ∑ k ∈ range (min r n + 1), F k at h₀
  rw [← hcut] at h₀
  have h := congrArg (fun z : ℂ => (-1) ^ n * 4 ^ n * z) h₀
  apply mul_left_cancel₀ (a := (-2 : ℂ) * c) (mul_ne_zero (by norm_num) hc)
  calc
    _ = _ := ?_
    _ = _ := h
    _ = _ := ?_
  · simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsign : (-1 : ℂ) ^ n * (-1) ^ (n - k) = (-1) ^ k := by
      rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]
      norm_num
    have hdiff : Complex.digamma (k - (1 / 2 : ℂ) + 1) -
        Complex.digamma (n - (1 / 2 : ℂ) + 1) =
          -2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ)) := by
      rw [show (k - 1 / 2 + 1 : ℂ) = 1 / 2 + k by ring,
        show (n - 1 / 2 + 1 : ℂ) = 1 / 2 + n by ring]
      linear_combination digamma_half_add k - digamma_half_add n
    rw [hdiff]
    calc
      _ = (-1 : ℂ) ^ k * ((n.centralBinom : ℂ) * (n.choose k : ℂ) * 4 ^ k /
          (k.centralBinom : ℂ)) * (k : ℂ) ^ r *
          (-2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ))) := by dsimp only [c]; ring
      _ = _ := by rw [← choose_sub_half_scaled n k hkn, ← hsign]; ring
  · rw [← mul_assoc (-2 * c), hscale]
    simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn : k < n := lt_of_lt_of_le (mem_range.mp hk) (min_le_right _ _)
    let d := n - k - 1
    have hm : n - k = d + 1 := by dsimp only [d]; omega
    have hfour : (4 : ℂ) ^ n = 4 ^ k * 4 ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    have hsign : (-1 : ℂ) ^ n * (-1) ^ d = -((-1) ^ k) := by
      rw [← pow_add, show n + d = k + 2 * d + 1 by dsimp only [d]; omega,
        pow_succ, pow_add, pow_mul]
      norm_num
    have hdiff : Complex.digamma (1 / 2 + 1) - Complex.digamma ((1 / 2 : ℂ) - n + k + 1) =
        2 * (1 - (oddHarmonic d : ℂ)) := by
      have hi : ((n : ℂ) - k) = (d : ℂ) + 1 := by
        rw [← Nat.cast_sub hkn.le, hm, Nat.cast_succ]
      rw [show (1 / 2 - n + k + 1 : ℂ) = 1 / 2 - (d : ℂ) by linear_combination -hi]
      have hone : (oddHarmonic 1 : ℂ) = 1 := by norm_num [oddHarmonic_succ]
      have h1 := digamma_half_add 1
      simp only [Nat.cast_one, hone, mul_one] at h1
      linear_combination h1 + digamma_half_sub d
    dsimp only [F]
    rw [hfour, hdiff]
    calc
      _ = (-1 : ℂ) ^ n * 4 ^ k * (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
          (4 ^ (n - k) * Ring.choose (1 / 2 : ℂ) (n - k)) *
          (2 * (1 - (oddHarmonic d : ℂ))) := by ring
      _ = _ := by
        change _ = -2 * ((-1 : ℂ) ^ k / (2 * ((n - k : ℕ) : ℂ) - 1) *
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * 4 ^ k *
          ((n - k).centralBinom : ℂ) * (1 - (oddHarmonic d : ℂ)))
        rw [hm, choose_pos_half_succ_scaled, Nat.cast_succ,
          show 2 * ((d : ℂ) + 1) - 1 = 2 * d + 1 by ring, ← neg_neg ((-1 : ℂ) ^ k), ← hsign]
        ring

namespace centralBinomPowSum_oddHarmonic_eq_rStirling

open sum_four_pow_centralBinom_oddHarmonic_eq_stirling
open sum_choose_sub_harmonic_diff_stirling (shiftedCoeff)

-- Rewrite the ratio in `choose_add_half_scaled` in the form used in Proposition 2.
-- Both binomial products give (2n+1)! after multiplication by (k! (n-k)!)².
private theorem choose_add_half_scaled_choose (n k : ℕ) (hk : k ≤ n) :
    (4 : ℂ) ^ n * Ring.choose ((n : ℂ) + 1 / 2) (n - k) =
      4 ^ k * ((2 * n + 1).choose (2 * k + 1) : ℂ) * ((n - k).centralBinom : ℂ) /
        (n.choose k : ℂ) := by
  have hfac (a b : ℕ) (hab : b ≤ a) :
      (a.choose b : ℂ) * (b.factorial : ℂ) * ((a - b).factorial : ℂ) =
        (a.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hab
  have hcentral (a : ℕ) :
      (a.centralBinom : ℂ) * (a.factorial : ℂ) ^ 2 = ((2 * a).factorial : ℂ) := by
    have h := hfac (2 * a) a (by omega)
    rwa [show 2 * a - a = a by omega, ← Nat.centralBinom_eq_two_mul_choose,
      mul_assoc, ← pow_two] at h
  have hodd (a : ℕ) :
      (2 * (a : ℂ) + 1) * a.centralBinom * (a.factorial : ℂ) ^ 2 =
        ((2 * a + 1).factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ← hcentral, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, mul_assoc]
  have hfactorial (a : ℕ) : (a.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero a
  have hbin : ((2 * n + 1).choose (2 * k + 1) : ℂ) * ((n - k).centralBinom : ℂ) *
      ((2 * (k : ℂ) + 1) * k.centralBinom) =
        (2 * (n : ℂ) + 1) * n.centralBinom * (n.choose k : ℂ) ^ 2 := by
    apply mul_right_cancel₀ (b := ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) ^ 2)
      (pow_ne_zero _ (mul_ne_zero (hfactorial _) (hfactorial _)))
    calc
      _ = ((2 * n + 1).choose (2 * k + 1) : ℂ) *
          ((2 * k + 1).factorial : ℂ) * ((2 * (n - k)).factorial : ℂ) := by
        rw [← hodd, ← hcentral]
        ring
      _ = ((2 * n + 1).factorial : ℂ) := by
        simpa only [show 2 * n + 1 - (2 * k + 1) = 2 * (n - k) by omega] using
          hfac (2 * n + 1) (2 * k + 1) (by omega)
      _ = _ := by
        rw [← hodd, ← hfac n k hk]
        ring
  have hkodd : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
  have hkcentral : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hchoose : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [choose_add_half_scaled n k hk]
  field_simp
  linear_combination -hbin

-- The signs from the negative half-integer coefficient cancel on the left of Theorem 4.
private theorem signed_choose_neg_half (k : ℕ) :
    (-1 : ℂ) ^ k * Ring.choose (-(1 / 2)) k = (k.centralBinom : ℂ) / 4 ^ k := by
  have hsign : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  apply (eq_div_iff (pow_ne_zero _ (by norm_num))).2
  calc
    _ = (-1 : ℂ) ^ k * (4 ^ k * Ring.choose (-(1 / 2)) k) := by ring
    _ = _ := by rw [choose_neg_half_scaled, ← mul_assoc, hsign, one_mul]

private theorem scaled_oddHarmonic_sum (n r : ℕ) :
    (4 : ℂ) ^ n * (centralBinomPowSum oddHarmonic r n : ℂ) =
      ∑ k ∈ range (min r n + 1), shiftedCoeff n r k *
        (4 ^ n * Ring.choose ((n : ℂ) + 1 / 2) (n - k)) *
          ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)) := by
  have ht (m : ℤ) : (-(1 / 2) : ℂ) ≠ m := fun h =>
    half_ne_int (-m) (by rw [Int.cast_neg, ← h, neg_neg])
  have heq : (centralBinomPowSum oddHarmonic r n : ℂ) =
      ∑ k ∈ range (min r n + 1), shiftedCoeff n r k *
        Ring.choose ((n : ℂ) + 1 / 2) (n - k) *
          ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)) := by
    apply mul_left_cancel₀ (a := (-2 : ℂ)) (by norm_num)
    rw [centralBinomPowSum]
    push_cast
    rw [mul_sum, mul_sum]
    convert sum_choose_harmonic_diff_rStirling n r (-(1 / 2)) ht using 1
    · apply sum_congr rfl
      intro k _
      rw [show (-(1 / 2) + 1 : ℂ) = 1 / 2 by norm_num,
        show (-(1 / 2) - k + 1 : ℂ) = 1 / 2 - k by ring, digamma_half_sub]
      calc
        _ = -2 * (((-1 : ℂ) ^ k * Ring.choose (-(1 / 2)) k) *
            (k : ℂ) ^ r * (oddHarmonic k : ℂ)) := by rw [signed_choose_neg_half]
        _ = _ := by ring
    · apply sum_congr rfl
      intro k _
      have hn := digamma_half_add (n + 1)
      have hk := digamma_half_add (k + 1)
      push_cast at hn hk
      have hdiff : Complex.digamma ((k : ℂ) - (-(1 / 2)) + 1) -
          Complex.digamma ((n : ℂ) - (-(1 / 2)) + 1) =
            -2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)) := by
        rw [show ((k : ℂ) - (-(1 / 2)) + 1) = 1 / 2 + ((k : ℂ) + 1) by ring,
          show ((n : ℂ) - (-(1 / 2)) + 1) = 1 / 2 + ((n : ℂ) + 1) by ring]
        linear_combination hk - hn
      rw [hdiff, sub_neg_eq_add, shiftedCoeff]
      ring
  rw [heq, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end centralBinomPowSum_oddHarmonic_eq_rStirling

open centralBinomPowSum_oddHarmonic_eq_rStirling
  sum_four_pow_centralBinom_oddHarmonic_eq_stirling in
open sum_choose_sub_harmonic_diff_stirling (shiftedCoeff) in
/-- **Odd harmonic central binomial sums via r-Stirling numbers.** For natural numbers $n$ and
$r$, let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, ${a \brace b}_s$ the
r-Stirling numbers of the second kind, and $S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$,
with $0^0 = 1$. Then
$$S_r^O(n) = \frac{1}{4^n} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k} 4^k
\binom{2n+1}{2k+1} \binom{2(n-k)}{n-k} \binom{n}{k}^{-1} (O_{n+1} - O_{k+1}).$$
Moreover $S_0^O(n) = (2n+1) \binom{2n}{n} 4^{-n} (O_{n+1} - 1)$ and
$S_1^O(n) = \frac{n(2n+1)}{3} \binom{2n}{n} 4^{-n} \big(O_{n+1} - \frac{1}{3}\big)$.

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 2 (`integers-2026-A109-prop-2`). -/
public theorem centralBinomPowSum_oddHarmonic_eq_rStirling (n r : ℕ) :
    centralBinomPowSum oddHarmonic r n =
        1 / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) * 4 ^ k *
            ((2 * n + 1).choose (2 * k + 1) : ℚ) * ((n - k).centralBinom : ℚ) /
              (n.choose k : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) ∧
      centralBinomPowSum oddHarmonic 0 n =
        (2 * n + 1) * (n.centralBinom : ℚ) / 4 ^ n * (oddHarmonic (n + 1) - 1) ∧
      centralBinomPowSum oddHarmonic 1 n =
        n * (2 * n + 1) / 3 * (n.centralBinom : ℚ) / 4 ^ n * (oddHarmonic (n + 1) - 1 / 3) := by
  have hfour : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hodd1 : oddHarmonic 1 = 1 := by norm_num [oddHarmonic_succ]
  have hdiag : rStirlingSecond n n n = 1 := by
    simpa using rStirlingSecond_add_self 0 n
  refine ⟨?_, ?_, ?_⟩
  · apply Rat.cast_injective (α := ℂ)
    push_cast
    apply mul_left_cancel₀ hfour
    rw [scaled_oddHarmonic_sum]
    rw [← mul_assoc, mul_one_div_cancel hfour, one_mul]
    apply sum_congr rfl
    intro k hk
    have hkn := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_right r n)
    rw [choose_add_half_scaled_choose n k hkn, shiftedCoeff]
    ring
  · apply Rat.cast_injective (α := ℂ)
    push_cast
    apply mul_left_cancel₀ hfour
    rw [scaled_oddHarmonic_sum]
    norm_num [shiftedCoeff, hdiag, choose_half_diagonal_scaled, hodd1]
    field_simp
  · by_cases hn : n = 0
    · subst n
      simp [centralBinomPowSum_zero]
    have hle : 1 ≤ n := by omega
    have hst0 : rStirlingSecond (1 + n) n n = n := by
      simpa using rStirlingSecond_add_self 1 n
    have hst1 : rStirlingSecond (1 + (n - 1)) n (n - 1) = 1 := by
      simpa [show 1 + (n - 1) = n by omega, sum_range_succ, Nat.stirlingSecond] using
        rStirlingSecond_add_add 1 1 (n - 1)
    have hbin1 := choose_add_half_scaled n 1 hle
    have hcentral1 : (1 : ℕ).centralBinom = 2 := rfl
    norm_num [Nat.choose_one_right, hcentral1] at hbin1
    have hodd2 : oddHarmonic 2 = 4 / 3 := by
      norm_num [oddHarmonic_succ 1, hodd1]
    apply Rat.cast_injective (α := ℂ)
    push_cast
    apply mul_left_cancel₀ hfour
    rw [scaled_oddHarmonic_sum, min_eq_left hle]
    norm_num [sum_range_succ, shiftedCoeff, hst0, hst1, hodd1, hodd2,
      choose_half_diagonal_scaled, hbin1]
    field_simp
    ring

end MetaMathlibExt
