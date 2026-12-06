/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour

/-!
# A prime factor `p ≡ −3 mod 8` of `ββ̄γγ̄` in the even case for `C₄ × C₄`

`c4Sq_norm_beta_gamma_prime_factor`: if `b₀ + b₂ ≡ b₁ + b₃ ≡ 0 (mod 2)`,
`ββ̄γγ̄ = 2⁴ (2t + 1)` and `b₀b₂ + b₁b₃ + c₀c₂ + c₁c₃ ≡ 2 (mod 4)`, then
`ββ̄γγ̄ = 2⁴ p (2m + 1)` for a prime `p ≡ −3 (mod 8)` and an integer `m`.

The proof writes both norms as differences of squares (Lemma 3 of the reference). The parity
hypotheses make the four quantities there even; halving them gives
`2t + 1 = (B² - 4E²)(B'² - 4F²)`, so `B`, `B'` are odd and `2t + 1 ≡ 1 + 4(E + F) (mod 8)`.
Lemma 5 of the reference turns the hypothesis on `b₀b₂ + b₁b₃ + c₀c₂ + c₁c₃` into
`d₀d₂ + d₄d₆ + d₁d₃ + d₅d₇` odd, and since `B` is odd, `E + F` has the same parity; hence
`2t + 1 ≡ 5 (mod 8)`. Since `ββ̄γγ̄` is the norm of `βγ`, `2t + 1` is a sum of two squares, and
such a number that is `5` modulo `8` is a prime `p ≡ 5 (mod 8)` times an odd integer.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
  INTEGERS 24 (2024), Article A30 (arXiv:2211.01597), Lemma 18.
-/

namespace MetaMathlibExt

namespace C4SqNormBetaGammaPrimeFactor

/-- If `x² + y² = 4T`, then `T` is a sum of two squares. -/
private theorem sq_add_sq_of_four_mul {x y T : ℤ} (h : x ^ 2 + y ^ 2 = 4 * T) :
    ∃ r s : ℤ, r ^ 2 + s ^ 2 = T := by
  have hx := Int.sq_emod_four x
  have hy := Int.sq_emod_four y
  obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, y = 2 * s := ⟨y / 2, by omega⟩
  refine ⟨r, s, mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_⟩
  rw [← h]
  ring

/-- A sum of two squares that is `5` modulo `8` is a prime `p ≡ 5 (mod 8)` times an odd
integer. The argument repeats that of the private Gaussian-norm instance of Corollary 3 in
`MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses`. -/
private theorem prime_five_mod_eight_mul_odd {r s : ℤ} (h : (r ^ 2 + s ^ 2) % 8 = 5) :
    ∃ p ∈ primesFiveModEight, ∃ m : ℤ, r ^ 2 + s ^ 2 = p * (2 * m + 1) := by
  let n := r.natAbs ^ 2 + s.natAbs ^ 2
  have hn : (n : ℤ) = r ^ 2 + s ^ 2 := by
    simp only [n, Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hn₅' : n % 8 = 5 := by omega
  have hn₅ : (n : ZMod 8) = 5 := by
    simpa using (ZMod.natCast_eq_natCast_iff' n 5 8).mpr hn₅'
  obtain ⟨g, b, hnFac, hb⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp
    (show ∃ x y : ℕ, n = x ^ 2 + y ^ 2 from ⟨_, _, rfl⟩)
  have hnot : ¬ 2 ∣ g ^ 2 * b := by rw [← hnFac]; omega
  have hg : g % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ g := by omega
    exact hnot (dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0)) _)
  have hbodd : ¬ 2 ∣ b := fun h => hnot (dvd_mul_of_dvd_right h _)
  have hb₀ : b ≠ 0 := by rintro rfl; exact hbodd (dvd_zero 2)
  have hgSq : (g : ZMod 8) ^ 2 = 1 := by
    have oddSq : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1 := by decide
    exact oddSq _ (by rw [ZMod.val_natCast]; omega)
  have hb₅ : (b : ZMod 8) = 5 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, hgSq, one_mul] using
      (show ((g ^ 2 * b : ℕ) : ZMod 8) = 5 from hnFac ▸ hn₅)
  have hex : ∃ p ∈ b.primeFactors, p % 8 = 5 := by
    by_contra! hnone
    have hall : ∀ p ∈ b.primeFactors, (p : ZMod 8) ^ b.factorization p = 1 := by
      intro p hp
      have hpOdd : ¬ 2 ∣ p := fun h => hbodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
      have hpFour := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hb
      have hpOne : p % 8 = 1 := by have := hnone p hp; omega
      rw [show (p : ZMod 8) = 1 by exact (ZMod.natCast_eq_natCast_iff' p 1 8).mpr hpOne,
        one_pow]
    have hb₁ : (b : ZMod 8) = 1 := by
      rw [Nat.prod_primeFactors_pow_factorization hb₀, Nat.cast_prod]
      simp only [Nat.cast_pow]
      exact Finset.prod_eq_one hall
    exact (by decide : (5 : ZMod 8) ≠ 1) (hb₅.symm.trans hb₁)
  obtain ⟨p, hp, hp₅⟩ := hex
  obtain ⟨q, hq⟩ := (Nat.dvd_of_mem_primeFactors hp).trans (show b ∣ n from by
    rw [hnFac]; exact dvd_mul_left _ _)
  have hqOdd : q % 2 = 1 := by
    have hnOdd : Odd n := Nat.odd_iff.mpr (by omega)
    rw [hq] at hnOdd
    exact Nat.odd_iff.mp (Nat.odd_mul.mp hnOdd).2
  have hpMem : (p : ℤ) ∈ primesFiveModEight :=
    ⟨by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos,
      Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_of_mem_primeFactors hp),
      by omega⟩
  refine ⟨p, hpMem, (q : ℤ) / 2, ?_⟩
  rw [← hn, hq, Nat.cast_mul]
  congr 1
  omega

/-- If `B² - 4E²` is odd, then so is `B`. -/
private theorem odd_of_odd_sq_sub_four_mul_sq {B E : ℤ} (h : Odd (B ^ 2 - 4 * E ^ 2)) :
    Odd B := by
  have hB := Int.sq_emod_four B
  have h' := Int.odd_iff.mp h
  exact Int.odd_iff.mpr (by omega)

/-- If `B² - 4E²` is odd, then `B² - 4E² ≡ 1 + 4E (mod 8)`. -/
private theorem sq_sub_four_mul_sq_mod_eight {B E : ℤ} (h : Odd (B ^ 2 - 4 * E ^ 2)) :
    ∃ u, B ^ 2 - 4 * E ^ 2 = 1 + 4 * E + 8 * u := by
  obtain ⟨k, hk⟩ := Int.eight_dvd_sq_sub_one_of_odd (odd_of_odd_sq_sub_four_mul_sq h)
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self E
  have hE : E * (E + 1) = E ^ 2 + E := by ring
  exact ⟨k - j, by omega⟩

/-- The odd part of `ββ̄γγ̄`, in terms of the differences `d₀, …, d₇`: under the parity
hypotheses of the even case, it is `5` modulo `8` when the cross-term sum is odd. -/
private theorem odd_part_mod_eight (d0 d1 d2 d3 d4 d5 d6 d7 t : ℤ)
    (h₀ : (d0 + d2 + (d4 + d6)) % 2 = 0) (h₁ : (d1 + d3 + (d5 + d7)) % 2 = 0)
    (hN : (((d0 + d2) ^ 2 + (d4 + d6) ^ 2 + (d1 + d3) ^ 2 + (d5 + d7) ^ 2) ^ 2 -
          4 * ((d0 + d2) * (d1 + d3) + (d4 + d6) * (d5 + d7)) ^ 2) *
        (((d0 - d2) ^ 2 + (d4 - d6) ^ 2 + (d1 - d3) ^ 2 + (d5 - d7) ^ 2) ^ 2 -
          4 * ((d0 - d2) * (d5 - d7) - (d4 - d6) * (d1 - d3)) ^ 2) = 2 ^ 4 * (2 * t + 1))
    (hc : (d0 * d2 + d4 * d6 + d1 * d3 + d5 * d7) % 2 = 1) :
    (2 * t + 1) % 8 = 5 := by
  generalize hcr : d0 * d2 + d4 * d6 + d1 * d3 + d5 * d7 = cr at hc
  generalize hA : (d0 + d2) ^ 2 + (d4 + d6) ^ 2 + (d1 + d3) ^ 2 + (d5 + d7) ^ 2 = A at hN
  generalize hD : (d0 + d2) * (d1 + d3) + (d4 + d6) * (d5 + d7) = D at hN
  generalize hA' : (d0 - d2) ^ 2 + (d4 - d6) ^ 2 + (d1 - d3) ^ 2 + (d5 - d7) ^ 2 = A' at hN
  generalize hS : (d0 - d2) * (d5 - d7) - (d4 - d6) * (d1 - d3) = S at hN
  obtain ⟨K, rfl⟩ : ∃ K, d0 = 2 * K - d2 - d4 - d6 := ⟨(d0 + d2 + d4 + d6) / 2, by omega⟩
  obtain ⟨L, rfl⟩ : ∃ L, d1 = 2 * L - d3 - d5 - d7 := ⟨(d1 + d3 + d5 + d7) / 2, by omega⟩
  -- Halves of the sums of squares and of the two inner products in Lemma 3.
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = 2 * (K ^ 2 - K * (d4 + d6) + L ^ 2 - L * (d5 + d7)) +
      (d4 + d6) ^ 2 + (d5 + d7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 2 * K * L - K * (d5 + d7) - L * (d4 + d6) +
      (d4 + d6) * (d5 + d7) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℤ, B' = 2 * K ^ 2 - 4 * K * d2 - 2 * K * d4 - 2 * K * d6 +
      2 * L ^ 2 - 4 * L * d3 - 2 * L * d5 - 2 * L * d7 + 2 * d2 ^ 2 + 2 * d2 * d4 +
      2 * d2 * d6 + 2 * d3 ^ 2 + 2 * d3 * d5 + 2 * d3 * d7 + d4 ^ 2 + d5 ^ 2 + d6 ^ 2 +
      d7 ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = K * d5 - K * d7 - L * d4 + L * d6 - d2 * d5 + d2 * d7 +
      d3 * d4 - d3 * d6 + d4 * d7 - d5 * d6 := ⟨_, rfl⟩
  have hXY : (B ^ 2 - 4 * E ^ 2) * (B' ^ 2 - 4 * F ^ 2) = 2 * t + 1 := by
    have hA2 : A = 2 * B := by rw [← hA, hB]; ring
    have hD2 : D = 2 * E := by rw [← hD, hE]; ring
    have hA'2 : A' = 2 * B' := by rw [← hA', hB']; ring
    have hS2 : S = 2 * F := by rw [← hS, hF]; ring
    refine mul_left_cancel₀ (by norm_num : (2 : ℤ) ^ 4 ≠ 0) ?_
    rw [← hN, hA2, hD2, hA'2, hS2]
    ring
  clear hN hA hD hA' hS
  obtain ⟨hXo, hYo⟩ := Int.odd_mul.mp (hXY ▸ odd_two_mul_add_one t)
  obtain ⟨u, hu⟩ := sq_sub_four_mul_sq_mod_eight hXo
  obtain ⟨v, hv⟩ := sq_sub_four_mul_sq_mod_eight hYo
  have hmod : 2 * t + 1 = 1 + 4 * (E + F) + 8 * (2 * E * F + u + v + 4 * E * v + 4 * F * u +
      8 * u * v) := by
    rw [← hXY, hu, hv]
    ring
  generalize 2 * E * F + u + v + 4 * E * v + 4 * F * u + 8 * u * v = w at hmod
  -- `B` odd means `(d₄ + d₆) + (d₅ + d₇)` is odd.
  have hodd : (d4 + d6 + (d5 + d7)) % 2 = 1 := by
    have hBo := Int.odd_iff.mp (odd_of_odd_sq_sub_four_mul_sq hXo)
    have h4 := Int.sq_emod_four (d4 + d6)
    have h5 := Int.sq_emod_four (d5 + d7)
    clear hXY hu hv hXo hYo hE hF hB' hcr hmod
    omega
  clear hXY hu hv hXo hYo hB hB'
  obtain ⟨M, rfl⟩ : ∃ M, d4 = 2 * M + 1 - d5 - d6 - d7 := ⟨(d4 + d6 + d5 + d7) / 2, by omega⟩
  -- Then `E + F ≡ cr (mod 2)`, a polynomial identity up to the even terms `x (x + 1)`.
  have hEF : E + F = cr + d2 * (d2 + 1) + d3 * (d3 + 1) + d5 * (d5 + 1) + d6 * (d6 + 1) -
      2 * (-K * L + K * d2 + K * d7 + 2 * L * M + L * d3 - L * d5 - L * d6 - L * d7 + L -
        M * d2 - M * d3 - M * d5 + M * d6 - 2 * M * d7 + d2 * d5 + d3 * d6 + d5 ^ 2 +
        2 * d5 * d7 + d6 + d7 ^ 2 - d7) := by
    rw [hE, hF, ← hcr]
    ring
  clear hE hF hcr
  obtain ⟨j2, hj2⟩ := Int.even_mul_succ_self d2
  obtain ⟨j3, hj3⟩ := Int.even_mul_succ_self d3
  obtain ⟨j5, hj5⟩ := Int.even_mul_succ_self d5
  obtain ⟨j6, hj6⟩ := Int.even_mul_succ_self d6
  omega

end C4SqNormBetaGammaPrimeFactor

open C4SqNormBetaGammaPrimeFactor in
/-- **A prime factor p ≡ −3 mod 8 of ββ̄γγ̄ in the even case (C₄²).** Let $a$ be an integer-valued
function on $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$, with associated integers $b_i$, $c_i$
$(0 \le i \le 3)$ and Gaussian integers $\beta$, $\gamma$, write $\beta\bar\beta$ and
$\gamma\bar\gamma$ for the norms of $\beta$ and $\gamma$, and let $P$ be the set of primes
$p \equiv -3 \pmod 8$. Suppose that $b_0 + b_2 \equiv b_1 + b_3 \equiv 0 \pmod 2$, that
$\beta\bar\beta\gamma\bar\gamma = 2^4(2t + 1)$ for some integer $t$, and that
$b_0b_2 + b_1b_3 + c_0c_2 + c_1c_3 \equiv 2 \pmod 4$. Then
$\beta\bar\beta\gamma\bar\gamma = 2^4 p(2m + 1)$ for some $p \in P$ and some integer $m$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 18 (`integers-2024-A30-lem-18`). -/
public theorem c4Sq_norm_beta_gamma_prime_factor (a : Fin 4 × Fin 4 → ℤ)
    (h₀ : c4SqB a 0 + c4SqB a 2 ≡ 0 [ZMOD 2]) (h₁ : c4SqB a 1 + c4SqB a 3 ≡ 0 [ZMOD 2])
    (hN : ∃ t, Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) = 2 ^ 4 * (2 * t + 1))
    (hQ : c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3 +
      c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3 ≡ 2 [ZMOD 4]) :
    ∃ p ∈ primesFiveModEight, ∃ m : ℤ,
      Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) = 2 ^ 4 * p * (2 * m + 1) := by
  obtain ⟨t, ht⟩ := hN
  -- The odd part `2t + 1` is `5` modulo `8`.
  have h₅ : (2 * t + 1) % 8 = 5 := by
    obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub a
    have hcross := ((c4SqD_cross_terms_mod_four a).1).trans hQ
    rw [hβ, hγ] at ht
    unfold Int.ModEq at h₀ h₁ hcross
    simp only [c4SqB] at h₀ h₁
    refine odd_part_mod_eight _ _ _ _ _ _ _ _ t ?_ ?_ ht (by omega)
    · simp [c4SqD]
      omega
    · simp [c4SqD]
      omega
  -- The odd part is a sum of two squares, since `ββ̄γγ̄` is the norm of `βγ`.
  obtain ⟨r, s, hrs⟩ : ∃ r s : ℤ, r ^ 2 + s ^ 2 = 2 * t + 1 := by
    have hnorm := Zsqrtd.norm_mul (c4SqBeta a) (c4SqGamma a)
    rw [ht, Zsqrtd.norm_def] at hnorm
    obtain ⟨x, y, hxy⟩ := sq_add_sq_of_four_mul (T := 4 * (2 * t + 1))
      (x := (c4SqBeta a * c4SqGamma a).re) (y := (c4SqBeta a * c4SqGamma a).im)
      (by rw [← mul_assoc]; norm_num at hnorm ⊢; linear_combination hnorm)
    exact sq_add_sq_of_four_mul hxy
  obtain ⟨p, hp, m, hm⟩ := prime_five_mod_eight_mul_odd (r := r) (s := s) (by omega)
  exact ⟨p, hp, m, by rw [ht, ← hrs, hm]; ring⟩

end MetaMathlibExt
