/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
public import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKind
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirlingSum

/-!
# Stirling convolution as a sum of Bernoulli numbers of the second kind

For natural numbers `1 ≤ k ≤ n`, the convolution `∑ i ∈ Finset.Icc k n, s(n,i) S(i,k)/i`
of the signed Stirling numbers of the first kind with the Stirling numbers of the second
kind equals `(-1)^(n-k) ((n-1)!/k!) ∑ l ∈ Finset.range (n-k+1), ((-1)^l/l!) B*_l`
(`sum_signed_stirlingSecond_div_eq`). Both sides satisfy the same recurrence in `n`: the
signed Stirling recurrence splits the sum into the shifted convolution of Farhi's
Theorem 13 (`sum_signed_stirlingSecond_div`) minus `(n-1)` times the previous row, while
consecutive partial sums on the right-hand side differ by a single term.

Statements from Bakir Farhi, "Formulas Involving Bernoulli
and Stirling Numbers of Both Kinds", *Journal of Integer
Sequences* 28 (2025), Article 25.2.6
(<https://cs.uwaterloo.ca/journals/JIS/VOL28/Farhi/farhi26.tex>),
Corollary 15.
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.BernoulliSecondKindWanted

open MetaMathlibExt

private theorem bernoulliSecond_zero : MetaMathlibExt.bernoulliSecond 0 = 1 := by
  rw [bernoulliSecond_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    signedStirlingFirst_self]
  norm_num

private theorem sum_succ_eq (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ i ∈ Finset.Icc k (m + 1),
      (MetaMathlibExt.signedStirlingFirst (m + 1) i : ℚ) *
        (Nat.stirlingSecond i k : ℚ) / i) =
      (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1).choose k : ℚ) *
        MetaMathlibExt.bernoulliSecond (m + 1 - k) -
      (m : ℚ) * (∑ i ∈ Finset.Icc k m,
        (MetaMathlibExt.signedStirlingFirst m i : ℚ) *
          (Nat.stirlingSecond i k : ℚ) / i) := by
  have hterm : ∀ i ∈ Finset.Icc k (m + 1),
      (MetaMathlibExt.signedStirlingFirst (m + 1) i : ℚ) *
          (Nat.stirlingSecond i k : ℚ) / i =
        (MetaMathlibExt.signedStirlingFirst m (i - 1) : ℚ) *
            (Nat.stirlingSecond i k : ℚ) / i -
          (m : ℚ) * ((MetaMathlibExt.signedStirlingFirst m i : ℚ) *
            (Nat.stirlingSecond i k : ℚ) / i) := by
    intro i hi
    have hi1 : 1 ≤ i := hk.trans (Finset.mem_Icc.mp hi).1
    have h1 : i - 1 + 1 = i := by omega
    have hs := MetaMathlibExt.signedStirlingFirst_succ_succ m (i - 1)
    rw [h1] at hs
    rw [hs]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hT := sum_signed_stirlingSecond_div (m + 1) k hk (show k ≤ m + 1 by omega)
  rw [Nat.add_sub_cancel] at hT
  have htail : (∑ i ∈ Finset.Icc k (m + 1),
        (MetaMathlibExt.signedStirlingFirst m i : ℚ) *
          (Nat.stirlingSecond i k : ℚ) / i) =
      (∑ i ∈ Finset.Icc k m,
        (MetaMathlibExt.signedStirlingFirst m i : ℚ) *
          (Nat.stirlingSecond i k : ℚ) / i) := by
    rw [Finset.sum_Icc_succ_top (show k ≤ m + 1 by omega)]
    have hz : MetaMathlibExt.signedStirlingFirst m (m + 1) = 0 :=
      MetaMathlibExt.signedStirlingFirst_eq_zero_of_lt (Nat.lt_succ_self m)
    rw [hz]
    simp
  rw [hT, htail]

private theorem rhs_succ_eq (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (-1 : ℚ) ^ (m + 1 - k) * ((m + 1 - 1).factorial : ℚ) / (k.factorial : ℚ) *
        (∑ l ∈ Finset.range (m + 1 - k + 1),
          ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * MetaMathlibExt.bernoulliSecond l) =
      (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1).choose k : ℚ) *
        MetaMathlibExt.bernoulliSecond (m + 1 - k) -
      (m : ℚ) * ((-1 : ℚ) ^ (m - k) * ((m - 1).factorial : ℚ) / (k.factorial : ℚ) *
        (∑ l ∈ Finset.range (m - k + 1),
          ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * MetaMathlibExt.bernoulliSecond l)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd hkm (by omega)
  · have hmk : m + 1 - k = (m - k) + 1 := by omega
    have hH : (∑ l ∈ Finset.range (m + 1 - k + 1),
          ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * MetaMathlibExt.bernoulliSecond l) =
        (∑ l ∈ Finset.range (m - k + 1),
          ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * MetaMathlibExt.bernoulliSecond l) +
        ((-1 : ℚ) ^ (m + 1 - k) / ((m + 1 - k).factorial : ℚ)) *
          MetaMathlibExt.bernoulliSecond (m + 1 - k) := by
      rw [hmk, Finset.sum_range_succ]
    have hs : (-1 : ℚ) ^ (m + 1 - k) = -(-1 : ℚ) ^ (m - k) := by
      rw [hmk, pow_succ]
      ring
    have hA2 : (-1 : ℚ) ^ (m - k) * (-1 : ℚ) ^ (m - k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hfact : (m : ℚ) * (((m - 1).factorial : ℕ) : ℚ) = ((m.factorial : ℕ) : ℚ) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      simp [Nat.factorial_succ]
    have hC0 : ((m + 1).choose k : ℚ) * (k.factorial : ℚ) * ((m + 1 - k).factorial : ℚ) =
        (((m + 1).factorial : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 1 by omega)
    have hF0 : (((m + 1).factorial : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * ((m.factorial : ℕ) : ℚ) := by
      simp [Nat.factorial_succ]
    have hC : ((m + 1).choose k : ℚ) * (k.factorial : ℚ) * ((m + 1 - k).factorial : ℚ) =
        ((m.factorial : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
      linear_combination hC0 + hF0
    have hkf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hf3 : ((m + 1 - k).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    rw [Nat.add_sub_cancel, hH, hs]
    generalize (∑ l ∈ Finset.range (m - k + 1),
      ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * MetaMathlibExt.bernoulliSecond l) = H
    field_simp
    linear_combination (((m.factorial : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) *
      MetaMathlibExt.bernoulliSecond (m + 1 - k)) * hA2 +
      ((-1 : ℚ) ^ (m - k) * ((m + 1 - k).factorial : ℚ) * ((m + 1 : ℕ) : ℚ) * H) *
      hfact - MetaMathlibExt.bernoulliSecond (m + 1 - k) * hC

private theorem diag_lhs (m : ℕ) :
    (∑ i ∈ Finset.Icc (m + 1) (m + 1),
      (MetaMathlibExt.signedStirlingFirst (m + 1) i : ℚ) *
        (Nat.stirlingSecond i (m + 1) : ℚ) / i) =
      1 / ((m + 1 : ℕ) : ℚ) := by
  rw [Finset.Icc_self, Finset.sum_singleton, signedStirlingFirst_self, Nat.stirlingSecond_self]
  norm_num

private theorem diag_rhs (m : ℕ) :
    (-1 : ℚ) ^ (m + 1 - (m + 1)) * ((m + 1 - 1).factorial : ℚ) / ((m + 1).factorial : ℚ) *
        (∑ l ∈ Finset.range (m + 1 - (m + 1) + 1),
          ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * MetaMathlibExt.bernoulliSecond l) =
      1 / ((m + 1 : ℕ) : ℚ) := by
  rw [Nat.sub_self, Nat.add_sub_cancel, pow_zero, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, bernoulliSecond_zero, mul_one,
    one_mul, mul_one]
  have hmf : ((m.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **Stirling convolution as a sum of Bernoulli numbers of the second kind.** Let $s(m, j)$ be
the signed Stirling numbers of the first kind, $S(m, j)$ the Stirling numbers of the second kind
and $B_m^*$ the Bernoulli numbers of the second kind. For all natural numbers $n$ and $k$ with
$1 \le k \le n$,
$$\sum_{i=k}^{n} \frac{s(n, i) \, S(i, k)}{i} =
(-1)^{n-k} \, \frac{(n-1)!}{k!} \sum_{l=0}^{n-k} \frac{(-1)^l}{l!} \, B_l^*.$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Corollary 15. -/
public theorem sum_signed_stirlingSecond_div_eq (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (MetaMathlibExt.signedStirlingFirst n i : ℚ) *
          (Nat.stirlingSecond i k : ℚ) / i =
      (-1 : ℚ) ^ (n - k) *
        ((n - 1).factorial : ℚ) / k.factorial *
        ∑ l ∈ Finset.range (n - k + 1),
          ((-1 : ℚ) ^ l / l.factorial) * MetaMathlibExt.bernoulliSecond l
    := by
  induction n generalizing k with
  | zero =>
    exact absurd hkn (by omega)
  | succ m ih =>
    by_cases hkk : k = m + 1
    · subst hkk
      rw [diag_lhs, diag_rhs]
    · have hkm : k ≤ m := by omega
      have hA := sum_succ_eq m k hk hkm
      have hR := rhs_succ_eq m k hk hkm
      have hI := ih k hk hkm
      rw [hA, hR, hI]

end MathlibExt.NumberTheory.BernoulliSecondKindWanted
