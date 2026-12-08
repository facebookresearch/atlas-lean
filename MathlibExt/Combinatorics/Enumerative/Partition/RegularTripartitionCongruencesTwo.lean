/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruences
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence

/-!
# Congruences for 2-regular tripartitions

Modulo 3, the cube of the single-partition series is supported in degrees divisible by 3.
Modulo 2, the single-partition series is Euler's product, so Jacobi's identity gives the
support of its cube. This proves the congruences without a three-dissection.
For a prime $p \ge 5$, natural numbers $\alpha,n$, and $1 \le i < p$, eight times the
index in Theorem 1, congruence (13), plus one has odd $p$-adic valuation. This rules out
triangular indices and gives even parity.
For an odd prime $p$, natural numbers $\alpha,n$, and $1 \le i < p$, the index in
Theorem 2, congruence (21), is not triangular: eight times that index plus one has odd
$p$-adic valuation. The count at that index is therefore even.

## References

* Mohammed L. Nadji and Moussa Ahmia, *Congruences for ℓ-Regular Tripartitions for ℓ ∈ {2, 3}*,
  INTEGERS 24 (2024), Article A86, pp. 1–12, equations (1), (2), (9) and Corollary 1;
  Theorem 1, congruence (13), p. 5; Theorem 2, congruence (21), p. 6 (triangular-number support
  in equation (23), p. 6).
  https://math.colgate.edu/~integers/y86/y86.pdf
* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, pp. 1–10,
  Lemma 8 (p. 6), the parity criterion. https://math.colgate.edu/~integers/aa4/aa4.pdf
* Bruce C. Berndt, *Number Theory in the Spirit of Ramanujan*, American Mathematical Society,
  2006, Theorem 1.3.9 (Jacobi's cube identity, cited in equation (2) above).
* J. W. L. Glaisher, *A theorem in partitions*, Messenger of Mathematics 12 (1883),
  pp. 158–170 (equivalence of parts restricted by divisibility and by multiplicity).
* The modulo-two argument uses `tripleTwo_odd_iff_triangular` from `KTupleRegularPartitions`.
  The index calculation for Theorem 1 adapts `regularTripartitionCount_three_prime_three_mod_four`
  in `MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruences`.
-/

open PowerSeries

namespace MetaMathlibExt

private def twoRegularPartitionSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((Nat.Partition.countRestricted n 2).card : R)

private theorem coeff_twoRegularPartitionSeries_cube (R : Type*) [CommSemiring R] (n : ℕ) :
    coeff n (twoRegularPartitionSeries R ^ 3) = (regularTripartitionCount 2 n : R) := by
  rw [pow_succ', pow_two, coeff_mul]
  simp only [twoRegularPartitionSeries, coeff_mk, coeff_mul, Finset.mul_sum, mul_assoc,
    regularTripartitionCount, Nat.cast_sum, Nat.cast_mul,
    Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 2)]

-- Frobenius sends each degree to three times that degree, as in the cyclic rotation of triples.
private theorem three_dvd_twoRegularTripartitionCount {n : ℕ} (hn : ¬ 3 ∣ n) :
    3 ∣ regularTripartitionCount 2 n := by
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  rw [← coeff_twoRegularPartitionSeries_cube, ← map_frobenius_expand 3 (by decide), coeff_map,
    coeff_expand_of_not_dvd _ _ _ hn, map_zero]

/-- **Equality of the two regular tripartition counts.** For all natural numbers $\ell$ and $n$,
the antidiagonal count of $\ell$-regular tripartitions of $n$ equals the count obtained by
specializing the recursive tuple count to triples. -/
public theorem regularTripartitionCount_eq_tripleRegularPartitionCount (ℓ n : ℕ) :
    regularTripartitionCount ℓ n = tripleRegularPartitionCount ℓ n := by
  have hsingle (m : ℕ) : kTupleRegularPartitionCount ℓ 1 m = lRegularPartitionCount ℓ m := by
    rw [kTupleRegularPartitionCount_succ]
    simp only [kTupleRegularPartitionCount_zero, Nat.sub_eq_zero_iff_le, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi him
      have hnot : ¬ m ≤ i := by have := Finset.mem_range.mp hi; omega
      simp [hnot]
    · simp
  simp only [regularTripartitionCount, tripleRegularPartitionCount,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, kTupleRegularPartitionCount_succ ℓ 2,
    kTupleRegularPartitionCount_succ ℓ 1, hsingle, Nat.Partition.restricted,
    lRegularPartitionCount, Finset.mul_sum, mul_assoc]

-- The public tuple-count criterion gives even parity off the triangular degrees.
private theorem two_dvd_of_not_triangular {n : ℕ} (hn : ∀ t : ℕ, (t + 1).choose 2 ≠ n) :
    2 ∣ regularTripartitionCount 2 n := by
  rw [regularTripartitionCount_eq_tripleRegularPartitionCount, Nat.dvd_iff_mod_eq_zero]
  by_contra h
  obtain ⟨t, ht⟩ := (tripleTwo_odd_iff_triangular n).mp (by omega)
  exact hn t (by simpa only [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (t + 1) t] using
    ht.symm)

private theorem two_dvd_twoRegularTripartitionCount (n : ℕ) :
    2 ∣ regularTripartitionCount 2 (3 * n + 2) := by
  apply two_dvd_of_not_triangular
  intro t ht
  have h := two_mul_choose_two_succ t
  rw [ht] at h
  have hm := congrArg (· % 3) h
  rw [Nat.mul_mod t (t + 1), Nat.add_mod t 1] at hm
  have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at hm <;> omega

/-- **Congruences modulo 3 and 6 for 2-regular tripartitions.** Let $T_2(m)$ be the number of
$2$-regular tripartitions of $m$. For every natural number $n$, $3 \mid T_2(3n + 1)$ and
$6 \mid T_2(3n + 2)$.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Corollary 1. -/
public theorem regularTripartitionCount_two_mod_three_six (n : ℕ) :
    3 ∣ regularTripartitionCount 2 (3 * n + 1) ∧ 6 ∣ regularTripartitionCount 2 (3 * n + 2) := by
  refine ⟨three_dvd_twoRegularTripartitionCount (by omega), ?_⟩
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (two_dvd_twoRegularTripartitionCount n) (three_dvd_twoRegularTripartitionCount (by omega))

/-- **Even 2-regular tripartition counts for primes at least 5.** Let $T_2(n)$ be the number of
2-regular tripartitions of $n$. For every prime $p \ge 5$, all natural numbers $\alpha$ and $n$,
and every $i$ with $1 \le i \le p - 1$, the number
$T_2\bigl(3 p^{2\alpha+1} (p n + i) + (p^{2\alpha+2} - 1)/8\bigr)$ is even (the division is
exact).

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Theorem 1 (congruence (13)). -/
public theorem regularTripartitionCount_two_prime_ge_five_even
    (p α n i : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hi : 1 ≤ i) (hip : i < p) :
    2 ∣ regularTripartitionCount 2
      (3 * p ^ (2 * α + 1) * (p * n + i) + (p ^ (2 * α + 2) - 1) / 8) := by
  let k := 3 * p ^ (2 * α + 1) * (p * n + i) + (p ^ (2 * α + 2) - 1) / 8
  change 2 ∣ regularTripartitionCount 2 k
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hsq : p ^ 2 ≡ 1 [MOD 8] := by
    rcases hr with h | h | h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]
  have hmod : p ^ (2 * α + 2) ≡ 1 [MOD 8] := by
    simpa only [← pow_mul, Nat.mul_add, mul_one, one_pow] using hsq.pow (α + 1)
  have hexact : 8 * ((p ^ (2 * α + 2) - 1) / 8) + 1 = p ^ (2 * α + 2) := by
    change p ^ (2 * α + 2) % 8 = 1 at hmod
    omega
  let b := 24 * (p * n + i) + p
  have hindex : 8 * k + 1 = p ^ (2 * α + 1) * b := by
    dsimp [k, b]
    rw [Nat.mul_add, add_assoc, hexact, pow_succ p (2 * α + 1)]
    ring
  have hnd : ¬ p ∣ 24 := by
    rw [show 24 = 2 ^ 3 * 3 by decide, hp.dvd_mul]
    exact not_or_intro
      (fun h ↦ Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) (hp.dvd_of_dvd_pow h))
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hi' : ¬ p ∣ p * n + i := by
    rw [Nat.dvd_add_right (dvd_mul_right p n)]
    exact Nat.not_dvd_of_pos_of_lt hi hip
  have hb : ¬ p ∣ b := by
    dsimp [b]
    rw [Nat.dvd_add_left (dvd_refl p), hp.dvd_mul]
    exact not_or_intro hnd hi'
  apply two_dvd_of_not_triangular (n := k)
  intro t ht
  have htwo := two_mul_choose_two_succ t
  rw [ht] at htwo
  have htsq : (2 * t + 1) ^ 2 = 8 * k + 1 := by nlinarith only [htwo]
  have hval := congrArg (fun m : ℕ ↦ m.factorization p) (hindex.symm.trans htsq.symm)
  change (p ^ (2 * α + 1) * b).factorization p = ((2 * t + 1) ^ 2).factorization p at hval
  have hb₀ : b ≠ 0 := fun h ↦ hb (h.symm ▸ dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb₀,
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hb,
    add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  omega

/-- **Even 2-regular tripartition counts for odd primes.** Let $T_2(n)$ be the number of 2-regular
tripartitions of $n$. For every odd prime $p$, all natural numbers $\alpha$ and $n$, and every $i$
with $1 \le i \le p - 1$, the number
$T_2\bigl(9 p^{2\alpha+1} (p n + i) + (9 p^{2\alpha+2} - 1)/8\bigr)$ is even (the division is
exact).

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Theorem 2 (congruence (21)). -/
public theorem regularTripartitionCount_two_odd_prime_even
    (p α n i : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hi : 1 ≤ i) (hip : i < p) :
    2 ∣ regularTripartitionCount 2
      (9 * p ^ (2 * α + 1) * (p * n + i) + (9 * p ^ (2 * α + 2) - 1) / 8) := by
  have hbase : 9 * p ^ (2 * α + 2) = (3 * p ^ (α + 1)) ^ 2 := by
    rw [show 2 * α + 2 = (α + 1) * 2 by omega, pow_mul, mul_pow]
    norm_num
  have hoffset : 8 * ((9 * p ^ (2 * α + 2) - 1) / 8) + 1 = 9 * p ^ (2 * α + 2) := by
    rw [hbase]
    obtain ⟨k, hk⟩ := (show Odd (3 : ℕ) by decide).mul ((hp.odd_of_ne_two hp2).pow (n := α + 1))
    have hsq : (2 * k + 1) ^ 2 = 8 * (k + 1).choose 2 + 1 := by
      nlinarith only [two_mul_choose_two_succ k]
    rw [hk, hsq, Nat.add_sub_cancel]
    simp
  apply two_dvd_of_not_triangular
  intro t ht
  have hsq : (2 * t + 1) ^ 2 = 3 ^ 2 * (p ^ (2 * α + 1) * (8 * (p * n + i) + p)) := by
    calc
      _ = 8 * (t + 1).choose 2 + 1 := by nlinarith only [two_mul_choose_two_succ t]
      _ = _ := by
        rw [ht, mul_add, add_assoc, hoffset, show 2 * α + 2 = (2 * α + 1) + 1 by omega,
          pow_succ]
        ring
  have hndvd : ¬ p ∣ 8 * (p * n + i) + p := by
    rw [← Nat.dvd_add_iff_left (dvd_refl p)]
    intro hd
    rcases hp.dvd_or_dvd hd with h8 | hsum
    · have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8)
      exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h2)
    · have hdi := (Nat.dvd_add_iff_right (dvd_mul_right p n)).mpr hsum
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hip) hdi
  -- The factor 9 contributes an even multiplicity, including when p = 3.
  have : Fact p.Prime := ⟨hp⟩
  have hfactor : 8 * (p * n + i) + p ≠ 0 := by omega
  have hpow : p ^ (2 * α + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hvaluation := congrArg (multiplicity p) hsq
  rw [Nat.multiplicity_mul (by decide : (3 : ℕ) ^ 2 ≠ 0) (mul_ne_zero hpow hfactor),
    Nat.multiplicity_mul hpow hfactor, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hndvd, Nat.multiplicity_pow, Nat.multiplicity_pow]
    at hvaluation
  omega

end MetaMathlibExt
