/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-!
# The odd Alzer–Richards binomial sum

Reflecting the half-integer binomial in the denominator gives a signed convolution.
Vandermonde's identity evaluates it as a product valid at every complex argument, including
where the quotient in the regular formula is undefined.

## References

* [Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and Various
  Related Results*, INTEGERS 25 (2025), Article A61](https://math.colgate.edu/~integers/z61/z61.pdf#page=8),
  Corollary 2 (ii), Equation (20). The paper uses a hypergeometric evaluation and continuity;
  the proof here uses finite algebra instead.
* The half-integer weight calculation and signed convolution follow the analogous argument in
  `MathlibExt.Combinatorics.Enumerative.AlzerRichardsEvenBinomialSum`.
-/

namespace MetaMathlibExt

open Finset

namespace sum_choose_mul_choose_div_choose_of_odd

private lemma choose_step (z : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * Ring.choose z (k + 1) = z * Ring.choose (z - 1) k := by
  simpa [nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose z (n := k + 1) (k := 1) (by omega)

-- The even factors in (2(t+k)+1)! account for the ordinary factorials.
private lemma half_choose (t k : ℕ) :
    (4 : ℂ) ^ k * Ring.choose ((t : ℂ) + k + 1 / 2) k * k.factorial *
        (t + k).factorial * (2 * t + 1).factorial =
      (2 * (t + k) + 1).factorial * (t.factorial : ℂ) := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have h := choose_step ((t : ℂ) + (k + 1) + 1 / 2) k
    rw [show (t : ℂ) + (k + 1) + 1 / 2 - 1 = t + k + 1 / 2 by ring] at h
    rw [Nat.add_succ t k, show 2 * (t + k + 1) + 1 = (2 * (t + k) + 1) + 1 + 1 by omega,
      Nat.factorial_succ ((2 * (t + k) + 1) + 1), Nat.factorial_succ (2 * (t + k) + 1),
      Nat.factorial_succ (t + k), Nat.factorial_succ k, pow_succ]
    push_cast
    linear_combination
      4 * (4 : ℂ) ^ k * k.factorial * (t + k + 1) * (t + k).factorial * (2 * t + 1).factorial * h +
      (2 * (t + k : ℂ) + 3) * (2 * (t + k) + 2) * ih

private lemma half_weight (n k : ℕ) (hk : k ≤ n) :
    (4 : ℂ) ^ k * Ring.choose ((n : ℂ) + 1 / 2) k * ((2 * n + 1 - k).choose (n + 1) : ℂ) =
      ((2 * n + 1 - k).choose k : ℂ) * (2 * n + 1).choose (n + 1) := by
  have h := half_choose (n - k) k
  rw [← Nat.cast_add, Nat.sub_add_cancel hk] at h
  rw [Nat.cast_choose ℂ (show n + 1 ≤ 2 * n + 1 - k by omega),
    Nat.cast_choose ℂ (show k ≤ 2 * n + 1 - k by omega),
    Nat.cast_choose ℂ (show n + 1 ≤ 2 * n + 1 by omega),
    show 2 * n + 1 - k - (n + 1) = n - k by omega,
    show 2 * n + 1 - k - k = 2 * (n - k) + 1 by omega,
    show 2 * n + 1 - (n + 1) = n by omega]
  have hf (r : ℕ) : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  generalize Ring.choose ((n : ℂ) + 1 / 2) k = c at h ⊢
  field_simp [hf]
  linear_combination h

private lemma choose_reflect (z : ℂ) (k : ℕ) :
    Ring.choose z k = (-1 : ℂ) ^ k * Ring.choose (-z + k - 1) k := by
  simpa only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one] using Ring.choose_neg (-z) k

private lemma choose_neg_one (k : ℕ) : Ring.choose (-1 : ℂ) k = (-1) ^ k := by
  rw [choose_reflect, show -(-1 : ℂ) + k - 1 = k by ring, Ring.choose_natCast]
  simp

private lemma signed_weight (n k : ℕ) (hk : k ≤ n) :
    ((2 * n + 1 - k).choose k : ℂ) /
        (2 ^ (2 * k) * Ring.choose ((k : ℂ) - n - 3 / 2) k) =
      (-1 : ℂ) ^ k * (2 * n + 1 - k).choose (n + 1) / (2 * n + 1).choose (n + 1) := by
  have hw := half_weight n k hk
  have ha : ((2 * n + 1 - k).choose k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 2 * n + 1 - k by omega)).ne'
  have hc : ((2 * n + 1).choose (n + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n + 1 ≤ 2 * n + 1 by omega)).ne'
  have hh : Ring.choose ((n : ℂ) + 1 / 2) k ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_mul] at hw
    exact (mul_ne_zero ha hc) hw.symm
  rw [choose_reflect, show -((k : ℂ) - n - 3 / 2) + k - 1 = n + 1 / 2 by ring,
    pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hh)) hc).2
  calc
    _ = (4 : ℂ) ^ k * Ring.choose ((n : ℂ) + 1 / 2) k * (2 * n + 1 - k).choose (n + 1) :=
      hw.symm
    _ = _ := by
      have hsign : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination -((4 : ℂ) ^ k * Ring.choose ((n : ℂ) + 1 / 2) k *
        (2 * n + 1 - k).choose (n + 1)) * hsign

-- Factor out the fixed-size choice, then convolve with `Ring.choose (-1)`.
private lemma sum_eq_product (n : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 1), ((2 * n + 1 - k).choose k : ℂ) * Ring.choose z (2 * n + 1 - k) /
        (2 ^ (2 * k) * Ring.choose ((k : ℂ) - n - 3 / 2) k) =
      Ring.choose z (n + 1) * Ring.choose (z - (n + 1) - 1) n / (2 * n + 1).choose (n + 1) := by
  rw [show z - (n + 1) - 1 = -1 + (z - (n + 1)) by ring,
    Ring.add_choose_eq n (Commute.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have h := Ring.choose_smul_choose z (show n + 1 ≤ 2 * n + 1 - k by omega)
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, show 2 * n + 1 - k - (n + 1) = n - k by omega] at h
  dsimp only
  rw [mul_div_right_comm, signed_weight n k hkn, choose_neg_one]
  linear_combination (-1 : ℂ) ^ k / (2 * n + 1).choose (n + 1) * h

-- Keep the shift identity cross-multiplied so it also holds at the zeros of either binomial.
private lemma shift_choose (z : ℂ) (n : ℕ) :
    z * Ring.choose (z - 1) n = (z - n) * Ring.choose z n := by
  cases n with
  | zero => simp
  | succ k =>
    have hp := Ring.choose_succ_succ (z - 1) k
    rw [sub_add_cancel] at hp
    push_cast
    linear_combination choose_step z k - z * hp

private lemma exceptional_denominator (n : ℕ) :
    (2 : ℂ) ^ (2 * n + 1) * Ring.choose ((n : ℂ) + 1 / 2) n =
      (2 * (n : ℂ) + 2) * (2 * n + 1).choose (n + 1) := by
  have hw := half_weight n n le_rfl
  have hchoose : (n + 1).choose n = n + 1 := by
    rw [← Nat.choose_symm (Nat.le_succ n), show n + 1 - n = 1 by omega, Nat.choose_one_right]
  rw [show 2 * n + 1 - n = n + 1 by omega, Nat.choose_self, Nat.cast_one, mul_one,
    hchoose, Nat.cast_add, Nat.cast_one] at hw
  rw [pow_succ, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num, mul_right_comm, hw]
  ring

end sum_choose_mul_choose_div_choose_of_odd

open sum_choose_mul_choose_div_choose_of_odd in
/-- **Closed form of the Alzer–Richards binomial sum for odd $m$.** Let $m$ be an odd positive
integer and $x$ a complex number, and write $\binom{z}{k} = z(z-1)\cdots(z-k+1)/k!$ for complex
$z$. Put
$$
S(x) = \sum_{k=0}^{(m-1)/2} \frac{\binom{m-k}{k} \binom{m+x}{m-k}}{2^{2k} \binom{k-m/2-1}{k}}.
$$
If $x \ne (1-m)/2$, then $S(x) = \frac{x}{x+(m-1)/2} \binom{x+m}{m}$; if $x = (1-m)/2$, then
$S(x) = \frac{(-1)^{(m-1)/2} (m+1)}{2^m \binom{m/2}{(m-1)/2}}$.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Corollary 2 (ii), Equation (20). -/
public theorem sum_choose_mul_choose_div_choose_of_odd {m : ℕ} (hmo : Odd m) (x : ℂ) :
    (x ≠ (1 - (m : ℂ)) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m / 2 - 1) k) =
        x / (x + ((m : ℂ) - 1) / 2) * Ring.choose (x + m) m) ∧
    (x = (1 - (m : ℂ)) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m / 2 - 1) k) =
        (-1 : ℂ) ^ ((m - 1) / 2) * (m + 1) / (2 ^ m * Ring.choose ((m : ℂ) / 2) ((m - 1) / 2)))
    := by
  obtain ⟨n, hn⟩ := hmo
  have hm : m = 2 * n + 1 := by omega
  subst m
  simp only [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1 - 1) / 2 = n by omega,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show (1 - (2 * (n : ℂ) + 1)) / 2 = -n by ring,
    show (2 * (n : ℂ) + 1 - 1) / 2 = n by ring,
    show (2 * (n : ℂ) + 1) / 2 = n + 1 / 2 by ring,
    show ∀ k : ℕ, (k : ℂ) - (n + 1 / 2) - 1 = k - n - 3 / 2 by intro k; ring,
    sum_eq_product]
  have hc : ((2 * n + 1).choose (n + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n + 1 ≤ 2 * n + 1 by omega)).ne'
  constructor
  · intro hx
    have hxn : x + n ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hx
    have hsplit := Ring.choose_smul_choose (x + (2 * (n : ℂ) + 1))
      (show n + 1 ≤ 2 * n + 1 by omega)
    rw [nsmul_eq_mul, show 2 * n + 1 - (n + 1) = n by omega, Nat.cast_add, Nat.cast_one,
      show x + (2 * (n : ℂ) + 1) - (n + 1) = x + n by ring] at hsplit
    have hshift := shift_choose (x + n) n
    rw [add_sub_cancel_right] at hshift
    rw [add_comm (2 * (n : ℂ) + 1) x, show x + (2 * (n : ℂ) + 1) - (n + 1) = x + n by ring]
    field_simp [hxn, hc]
    linear_combination Ring.choose (x + (2 * (n : ℂ) + 1)) (n + 1) * hshift - x * hsplit
  · rintro rfl
    rw [show 2 * (n : ℂ) + 1 + -n = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      show (((n + 1 : ℕ) : ℂ) - (n + 1) - 1) = -1 by push_cast; ring,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_mul, choose_neg_one,
      exceptional_denominator]
    have hn2 : (2 * (n : ℂ) + 2) ≠ 0 := by
      exact_mod_cast (show 2 * n + 2 ≠ 0 by omega)
    have hadd : 2 * (n : ℂ) + 1 + 1 = 2 * n + 2 := by ring
    rw [hadd]
    field_simp [hc, hn2]

end MetaMathlibExt
