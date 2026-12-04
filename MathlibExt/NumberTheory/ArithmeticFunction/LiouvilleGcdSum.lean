/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Finset.NatDivisors

/-!
# The Liouville-weighted gcd sum

This file proves multiplicativity and the prime-power formula for the rational divisor sum
`S(N) = ∑_{a,b ∣ N} λ(a) λ(b) gcd(a,b)² / (ab)`.

The proofs are adapted from the Formal-Math repository's formalization of K. Soundararajan,
*Integral factorial ratios* (2019), arXiv:1901.05133, Lemma 12.1.
-/

open Finset

namespace ArithmeticFunction

private def gcdTerm (a b : ℕ) : ℚ :=
  (liouville a : ℚ) * (liouville b : ℚ) * ((a.gcd b : ℚ) ^ 2 / (a * (b : ℚ)))

/-- The Liouville-weighted sum of `gcd(a,b)²/(ab)` over ordered pairs of divisors of `n`.
The divisor finset of zero is empty, so the sum vanishes there. -/
public def liouvilleGcdSum : ArithmeticFunction ℚ where
  toFun n := ∑ a ∈ n.divisors, ∑ b ∈ n.divisors, gcdTerm a b
  map_zero' := by simp

/-- The Liouville-weighted gcd sum as a double sum over divisors. -/
public theorem liouvilleGcdSum_apply (n : ℕ) :
    liouvilleGcdSum n =
      ∑ a ∈ n.divisors, ∑ b ∈ n.divisors,
        (liouville a : ℚ) * (liouville b : ℚ) * ((a.gcd b : ℚ) ^ 2 / (a * (b : ℚ))) := by
  simp only [liouvilleGcdSum, coe_mk, gcdTerm]

private theorem gcdTerm_mul {a c b d : ℕ} (hbc : b.Coprime c) (hda : d.Coprime a) (hbd : b.Coprime d) :
    gcdTerm (a * c) (b * d) = gcdTerm a b * gcdTerm c d := by
  have hgcd : (a * c).gcd (b * d) = a.gcd b * c.gcd d := by
    rw [hbd.gcd_mul, hbc.symm.gcd_mul_right_cancel, hda.symm.gcd_mul_left_cancel]
  simp only [gcdTerm, hgcd, liouville_apply_mul, Int.cast_mul, Nat.cast_mul, mul_pow]
  rw [show (a : ℚ) * c * (b * (d : ℚ)) = ((a : ℚ) * b) * (c * (d : ℚ)) by ac_rfl,
    ← div_mul_div_comm]
  ac_rfl

/-- The Liouville-weighted gcd sum is multiplicative on coprime inputs. -/
public theorem isMultiplicative_liouvilleGcdSum : liouvilleGcdSum.IsMultiplicative := by
  refine ⟨by simp [liouvilleGcdSum_apply, liouville_apply_one], ?_⟩
  intro m n h
  have sum_mul_divisors (f : ℕ → ℚ) :
      (∑ d ∈ (m * n).divisors, f d) = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a * b) := by
    rw [h.divisors_mul, sum_map]
    exact (sum_attach _ (fun x : ℕ × ℕ ↦ f (x.1 * x.2))).trans (sum_product _ _ _)
  simp only [liouvilleGcdSum, coe_mk]
  simp_rw [sum_mul_divisors]
  rw [sum_mul_sum]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun c hc ↦ ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun b hb ↦ sum_congr rfl fun d hd ↦ ?_
  have ham := (Nat.mem_divisors.mp ha).1
  have hcn := (Nat.mem_divisors.mp hc).1
  have hbm := (Nat.mem_divisors.mp hb).1
  have hdn := (Nat.mem_divisors.mp hd).1
  exact gcdTerm_mul
    ((h.coprime_dvd_left hbm).coprime_dvd_right hcn)
    ((h.coprime_dvd_left ham).coprime_dvd_right hdn).symm
    ((h.coprime_dvd_left hbm).coprime_dvd_right hdn)

private theorem gcdTerm_prime_pow_add {p : ℕ} (hp : p.Prime) (r j : ℕ) :
    gcdTerm (p ^ r) (p ^ (r + j)) = (-1 / (p : ℚ)) ^ j := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hgcd := Nat.gcd_eq_left (pow_dvd_pow p (Nat.le_add_right r j))
  have hsign : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [gcdTerm, liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp, hgcd,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_pow, div_pow]
  rw [pow_add (-1 : ℚ) r j, pow_add (p : ℚ) r j, ← mul_assoc ((-1 : ℚ) ^ r), hsign, one_mul]
  rw [← mul_assoc ((p : ℚ) ^ r), ← pow_two,
    div_mul_cancel_left₀ (pow_ne_zero 2 (pow_ne_zero r hp0)), div_eq_mul_inv]

/-- At a prime power, the diagonal contributes `k + 1` and each positive exponent gap
`j` contributes twice its weight `(-1 / p) ^ j` times the number `k + 1 - j` of pairs with that gap. -/
public theorem liouvilleGcdSum_prime_pow {p k : ℕ} (hp : p.Prime) :
    liouvilleGcdSum (p ^ k) =
      ((k + 1 : ℕ) : ℚ) + 2 * ∑ j ∈ Icc 1 k, ((k + 1 - j : ℕ) : ℚ) * (-1 / (p : ℚ)) ^ j := by
  let s := range (k + 1)
  let pairTerm (x : ℕ × ℕ) := gcdTerm (p ^ x.1) (p ^ x.2)
  let upper := (s ×ˢ s).filter fun x ↦ x.1 < x.2
  let lower := (s ×ˢ s).filter fun x ↦ x.2 < x.1
  have hdiag : (∑ x ∈ s.diag, pairTerm x) = ((k + 1 : ℕ) : ℚ) := by
    rw [sum_diag]
    calc
      _ = ∑ _r ∈ s, (1 : ℚ) := sum_congr rfl fun r _ ↦ by
        simpa only [Nat.add_zero, pow_zero] using gcdTerm_prime_pow_add hp r 0
      _ = _ := by simp [s]
  have hswap : (∑ x ∈ lower, pairTerm x) = ∑ x ∈ upper, pairTerm x := by
    refine sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
    · intro x
      simp [lower, upper, and_comm]
    · intro x _
      dsimp [pairTerm, gcdTerm]
      rw [Nat.gcd_comm, mul_comm (liouville _ : ℚ), mul_comm ((p ^ x.1 : ℕ) : ℚ)]
  have hupper : (∑ x ∈ upper, pairTerm x) =
      ∑ j ∈ Icc 1 k, ((k + 1 - j : ℕ) : ℚ) * (-1 / (p : ℚ)) ^ j := by
    calc
      (∑ x ∈ upper, pairTerm x) =
          ∑ x ∈ (Icc 1 k).sigma (fun j ↦ range (k + 1 - j)), (-1 / (p : ℚ)) ^ x.1 := by
        refine sum_nbij' (fun x ↦ ⟨x.2 - x.1, x.1⟩) (fun x ↦ (x.2, x.2 + x.1)) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨r, t⟩ hx
          simp only [upper, s, mem_filter, mem_product, mem_range] at hx
          simp only [mem_sigma, mem_Icc, mem_range]
          omega
        · rintro ⟨j, r⟩ hx
          simp only [mem_sigma, mem_Icc, mem_range] at hx
          simp only [upper, s, mem_filter, mem_product, mem_range]
          omega
        · rintro ⟨r, t⟩ hx
          simp only [upper, mem_filter] at hx
          simp [Nat.add_sub_cancel' hx.2.le]
        · rintro ⟨j, r⟩ _
          simp
        · rintro ⟨r, t⟩ hx
          have hrt : r < t := (mem_filter.mp hx).2
          dsimp [pairTerm]
          conv_lhs => rw [← Nat.add_sub_cancel' hrt.le]
          exact gcdTerm_prime_pow_add hp r (t - r)
      _ = _ := by simp [sum_sigma, sum_const, nsmul_eq_mul]
  have hpartition : (∑ x ∈ s ×ˢ s, pairTerm x) =
      (∑ x ∈ s.diag, pairTerm x) + ((∑ x ∈ upper, pairTerm x) + ∑ x ∈ lower, pairTerm x) := by
    let off := (s ×ˢ s).filter fun x ↦ x.1 ≠ x.2
    have hup : off.filter (fun x ↦ x.1 < x.2) = upper := by
      dsimp [off, upper]
      rw [filter_filter]
      exact filter_congr fun x _ ↦ by omega
    have hlow : off.filter (fun x ↦ ¬ x.1 < x.2) = lower := by
      dsimp [off, lower]
      rw [filter_filter]
      exact filter_congr fun x _ ↦ by omega
    rw [← sum_filter_add_sum_filter_not (s ×ˢ s) (fun x ↦ x.1 = x.2) pairTerm, ← diag_eq_filter]
    rw [show (∑ x ∈ off, pairTerm x) = _ from
      (sum_filter_add_sum_filter_not off (fun x ↦ x.1 < x.2) pairTerm).symm.trans (by rw [hup, hlow])]
  simp_rw [liouvilleGcdSum_apply, Nat.sum_divisors_prime_pow hp]
  change (∑ r ∈ s, ∑ t ∈ s, pairTerm (r, t)) = _
  rw [← sum_product, hpartition, hdiag, hswap, hupper, two_mul]

end ArithmeticFunction
