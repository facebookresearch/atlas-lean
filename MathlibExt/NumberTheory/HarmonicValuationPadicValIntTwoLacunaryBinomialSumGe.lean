/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Basic

/-!
# The `2`-adic valuation of lacunary binomial sums

Theorem 7 of Lengyel's *On the 2-Adic Valuation of Differences of Harmonic
Numbers*: for positive integers `a ≤ n`, `b` and `N` with
`ν₂(N) ≥ ⌊log₂ n⌋`, the `2`-adic valuation of
`∑_{m=1}^{⌊n/a⌋} (C(n + N, am) - C(n, am)) 2^{bm}` is at least
`ν₂(N) - ⌊log₂ n⌋ + b`.

By Vandermonde's identity each difference `C(n + N, am) - C(n, am)` is a sum
of products `C(n, i) C(N, j)` with `1 ≤ j ≤ am ≤ n`. When `j ≤ N` the
identity `j * C(N, j) = N * C(N - 1, j - 1)` gives
`2 ^ (ν₂(N) - ⌊log₂ n⌋) ∣ C(N, j)`, and when `j > N` the product is `0`.
Since `m ≥ 1`, the factor `2 ^ (b * m)` adds `b`, and every summand is
positive, so the sum is nonzero and divisibility bounds its valuation.

## Main results

* `padicValInt_two_lacunary_binomial_sum_ge`: the bound above.

## References

* Tamás Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
  Numbers*, INTEGERS 24 (2024), Article A27.
-/

namespace MetaMathlibExt

@[expose] public section

/-- Key estimate: `2 ^ (ν₂(N) - ⌊log₂ n⌋)` divides `C(N, j)` for `1 ≤ j ≤ n`. -/
private theorem pow_sub_log_dvd_choose {N n j : ℕ} (hN : 0 < N) (hj : 1 ≤ j)
    (hjn : j ≤ n) :
    2 ^ (padicValNat 2 N - Nat.log 2 n) ∣ N.choose j := by
  have := Fact.mk Nat.prime_two
  rcases lt_or_ge N j with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact dvd_zero _
  · obtain ⟨N', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
    have hC1 : (N' + 1).choose (j' + 1) ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
    have hC2 : N'.choose j' ≠ 0 := ne_of_gt (Nat.choose_pos (by omega))
    have hid := Nat.add_one_mul_choose_eq N' j'
    have hmul := congrArg (multiplicity 2) hid
    rw [Nat.multiplicity_mul (by omega) hC2, Nat.multiplicity_mul hC1 (by omega)] at hmul
    have hvj : multiplicity 2 (j' + 1) ≤ Nat.log 2 n :=
      (multiplicity_le_nat_log (j' + 1)).trans (Nat.log_mono_right hjn)
    rw [multiplicity_dvd_iff_le hC1, Nat.padicValNat_def]
    omega

/-- Vandermonde's identity with the `j = 0` term split off. -/
private theorem vandermonde_split (n N k : ℕ) :
    (n + N).choose k = n.choose k + ∑ ij ∈ (Finset.antidiagonal k).erase (k, 0),
      n.choose ij.1 * N.choose ij.2 := by
  have hmem : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr rfl
  rw [Nat.add_choose_eq, ← Finset.add_sum_erase _ _ hmem]
  congr 1
  simp

/-- The erased-antidiagonal sum is divisible by `2 ^ (ν₂(N) - ⌊log₂ n⌋)`. -/
private theorem dvd_erase_sum {n N k : ℕ} (hN : 0 < N) (hkn : k ≤ n) :
    2 ^ (padicValNat 2 N - Nat.log 2 n) ∣ ∑ ij ∈ (Finset.antidiagonal k).erase (k, 0),
      n.choose ij.1 * N.choose ij.2 := by
  refine Finset.dvd_sum fun ij hij => ?_
  rw [Finset.mem_erase, Finset.mem_antidiagonal] at hij
  obtain ⟨x, y⟩ := ij
  dsimp only at hij
  obtain ⟨hne, hadd⟩ := hij
  have hj1 : 1 ≤ y := by
    by_contra h
    have h0 : y = 0 := by omega
    have hx : x = k := by omega
    exact hne (Prod.ext hx h0)
  have hj2 : y ≤ n := by omega
  exact dvd_mul_of_dvd_right (pow_sub_log_dvd_choose hN hj1 hj2) _

/-- Each summand is divisible by `2 ^ (ν₂(N) - ⌊log₂ n⌋ + b)`. -/
private theorem per_term_dvd {a b n N m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < N) (hm1 : 1 ≤ m) (hm2 : m ≤ n / a) :
    2 ^ (padicValNat 2 N - Nat.log 2 n + b) ∣
      ((n + N).choose (a * m) - n.choose (a * m)) * 2 ^ (b * m) := by
  have hkn : a * m ≤ n := by
    rw [mul_comm a m]
    exact (Nat.le_div_iff_mul_le ha).mp hm2
  have hsplit := vandermonde_split n N (a * m)
  have hdiff : (n + N).choose (a * m) - n.choose (a * m) =
      ∑ ij ∈ (Finset.antidiagonal (a * m)).erase (a * m, 0),
        n.choose ij.1 * N.choose ij.2 := by
    omega
  have hdvd : 2 ^ (padicValNat 2 N - Nat.log 2 n)
      ∣ (n + N).choose (a * m) - n.choose (a * m) := by
    rw [hdiff]
    exact dvd_erase_sum hN hkn
  have hbm : b ≤ b * m := by
    have hb' : 0 ≤ b := le_of_lt hb
    have h := mul_le_mul_of_nonneg_left hm1 hb'
    simpa using h
  have hpow : 2 ^ (padicValNat 2 N - Nat.log 2 n + b)
      ∣ 2 ^ (padicValNat 2 N - Nat.log 2 n) * 2 ^ (b * m) := by
    rw [← pow_add]
    exact pow_dvd_pow 2 (by omega)
  exact hpow.trans (mul_dvd_mul hdvd dvd_rfl)

/-- Each summand is positive. -/
private theorem per_term_pos {a b n N m : ℕ} (hN : 0 < N) (hm1 : 1 ≤ m)
    (hm2 : m ≤ n / a) (ha : 0 < a) :
    0 < ((n + N).choose (a * m) - n.choose (a * m)) * 2 ^ (b * m) := by
  have hkn : a * m ≤ n := by
    rw [mul_comm a m]
    exact (Nat.le_div_iff_mul_le ha).mp hm2
  have hk1 : 1 ≤ a * m := by
    have h : 0 < a * m := mul_pos ha (by omega)
    omega
  have hsplit := vandermonde_split n N (a * m)
  have hdiff : (n + N).choose (a * m) - n.choose (a * m) =
      ∑ ij ∈ (Finset.antidiagonal (a * m)).erase (a * m, 0),
        n.choose ij.1 * N.choose ij.2 := by
    omega
  have hwit : (a * m - 1, 1) ∈ (Finset.antidiagonal (a * m)).erase (a * m, 0) := by
    rw [Finset.mem_erase, Finset.mem_antidiagonal]
    constructor
    · simp
    · change a * m - 1 + 1 = a * m
      exact Nat.sub_add_cancel hk1
  have hterm : 0 < n.choose (a * m - 1) * N.choose 1 :=
    mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hle := Finset.single_le_sum (f := fun ij => n.choose ij.1 * N.choose ij.2)
    (fun ij _ => Nat.zero_le _) hwit
  have hsum_pos : 0 < ∑ ij ∈ (Finset.antidiagonal (a * m)).erase (a * m, 0),
      n.choose ij.1 * N.choose ij.2 :=
    lt_of_lt_of_le hterm hle
  have hdiff_pos : 0 < (n + N).choose (a * m) - n.choose (a * m) := by
    rw [hdiff]
    exact hsum_pos
  exact mul_pos hdiff_pos (pow_pos two_pos _)

/-- **Theorem 7**: for positive integers `a ≤ n`, `b`, and `N` with
`ν₂(N) ≥ ⌊log₂ n⌋`,
`ν₂(∑_{m=1}^{⌊n/a⌋} (C(n + N, am) - C(n, am)) 2^{bm}) ≥ ν₂(N) - ⌊log₂ n⌋ + b`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 7, equation (5.1). -/
public theorem padicValInt_two_lacunary_binomial_sum_ge (a b n N : ℕ) (ha : 0 < a)
    (hb : 0 < b) (han : a ≤ n) (hN : 0 < N) (hv : Nat.log 2 n ≤ padicValNat 2 N) :
    (padicValNat 2 N : ℤ) - Nat.log 2 n + b ≤
      padicValInt 2 (∑ m ∈ Finset.Icc 1 (n / a),
        (((n + N).choose (a * m) : ℤ) - (n.choose (a * m) : ℤ)) * 2 ^ (b * m)) := by
  have := Fact.mk Nat.prime_two
  have hle_all : ∀ m ∈ Finset.Icc 1 (n / a),
      n.choose (a * m) ≤ (n + N).choose (a * m) := by
    intro m hm
    have hsplit := vandermonde_split n N (a * m)
    omega
  have hcast : (∑ m ∈ Finset.Icc 1 (n / a),
        (((n + N).choose (a * m) : ℤ) - (n.choose (a * m) : ℤ)) * 2 ^ (b * m))
      = ((∑ m ∈ Finset.Icc 1 (n / a),
        ((n + N).choose (a * m) - n.choose (a * m)) * 2 ^ (b * m) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.cast_mul, Nat.cast_sub (hle_all m hm), Nat.cast_pow, Nat.cast_ofNat]
  have hdvd : 2 ^ (padicValNat 2 N - Nat.log 2 n + b) ∣ ∑ m ∈ Finset.Icc 1 (n / a),
      ((n + N).choose (a * m) - n.choose (a * m)) * 2 ^ (b * m) := by
    refine Finset.dvd_sum fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact per_term_dvd ha hb hN hm1 hm2
  have hpos : 1 ≤ n / a := by
    have h := Nat.div_pos han ha
    omega
  have hne : (∑ m ∈ Finset.Icc 1 (n / a),
      ((n + N).choose (a * m) - n.choose (a * m)) * 2 ^ (b * m)) ≠ 0 := by
    apply ne_of_gt
    refine Finset.sum_pos (fun m hm => ?_) (Finset.nonempty_Icc.mpr hpos)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact per_term_pos hN hm1 hm2 ha
  rw [hcast, padicValInt.of_nat]
  have h := (multiplicity_dvd_iff_le hne).mp hdvd
  have heq : ((padicValNat 2 N - Nat.log 2 n + b : ℕ) : ℤ)
      = (padicValNat 2 N : ℤ) - Nat.log 2 n + b := by
    rw [Nat.cast_add, Nat.cast_sub hv]
  rw [← heq]
  exact_mod_cast h

end

end MetaMathlibExt
