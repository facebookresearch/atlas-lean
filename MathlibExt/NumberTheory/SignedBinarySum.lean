/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import MathlibExt.NumberTheory.SPerfect

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.Colex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed sums of powers of two

Choosing the sign of the largest power splits the representable integers
of a fixed length into two translates of the preceding range.
For coefficients in `{-1, m}`, the positions carrying `m` encode a binary integer.

## References

* Tyler Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*,
  Journal of Integer Sequences 27 (2024), Article 24.7.5, pp. 1–11, Lemma 7 and
  Corollary 8 (pp. 5–6), Theorem 9 (pp. 6–7), and Lemma 12 (pp. 8–9).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Signed power-of-two sums.** For natural numbers $m$, $s$ and $t$, an integer $n$ is a signed
power-of-two sum with coefficients in $\{-1, m\}$ over the range $s \le j \le t$ if
$n = \sum_{j=s}^{t} \lambda_j 2^j$ for some integers $\lambda_j$ with every
$\lambda_j \in \{-1, m\}$.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Lemma 7. -/
public def IsSignedPowTwoSum (m s t : ℕ) (n : ℤ) : Prop :=
  ∃ lam : ℕ → ℤ, (∀ j ∈ Finset.Icc s t, lam j = -1 ∨ lam j = (m : ℤ)) ∧
    n = ∑ j ∈ Finset.Icc s t, lam j * 2 ^ j

/-- **Example of a signed power-of-two sum.** The integer $1$ can be written as
$\sum_{j=0}^{1} \lambda_j 2^j$ with every $\lambda_j \in \{-1, 3\}$, namely
$1 = 3 \cdot 2^0 + (-1) \cdot 2^1$.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Lemma 7. -/
public theorem isSignedPowTwoSum_one : IsSignedPowTwoSum 3 0 1 1 := by
  refine ⟨fun j => if j = 0 then 3 else -1, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  · have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
    rw [hIcc]
    simp

end

namespace one_add_signedPowTwoSum_iff

/-- The sums with exponents from `1` to `k + 1` attain `2 + 4 * q`
for every `q` between `-2 ^ k` and `2 ^ k - 1`. -/
private theorem exists_coefficients (k : ℕ) (q : ℤ)
    (hlo : -(2 : ℤ) ^ k ≤ q) (hhi : q < 2 ^ k) :
    IsSignedPowTwoSum 1 1 (k + 1) (2 + 4 * q) := by
  induction k generalizing q with
  | zero =>
    simp only [pow_zero] at hlo hhi
    obtain rfl | rfl : q = -1 ∨ q = 0 := by omega
    · exact ⟨fun _ => -1, by simp, by decide⟩
    · exact ⟨fun _ => 1, by simp, by decide⟩
  | succ k ih =>
    let sign : ℤ := if q < 0 then -1 else 1
    have hsign : sign = -1 ∨ sign = 1 := by by_cases h : q < 0 <;> simp [sign, h]
    let r := q - sign * 2 ^ k
    have hr : -(2 : ℤ) ^ k ≤ r ∧ r < 2 ^ k := by
      rw [pow_succ] at hlo hhi
      by_cases h : q < 0 <;> simp [r, sign, h] <;> omega
    obtain ⟨lam, hlam, hsum⟩ := ih r hr.1 hr.2
    refine ⟨Function.update lam (k + 2) sign, ?_, ?_⟩
    · intro j hj
      by_cases he : j = k + 2
      · simpa [he] using hsign
      · rw [Function.update_of_ne he]
        apply hlam
        simp only [Finset.mem_Icc] at hj ⊢
        omega
    · have hprev (j : ℕ) (hj : j ∈ Finset.Icc 1 (k + 1)) :
          Function.update lam (k + 2) sign j * 2 ^ j = lam j * 2 ^ j := by
        have := (Finset.mem_Icc.mp hj).2
        rw [Function.update_of_ne (by omega : j ≠ k + 2)]
      rw [Finset.sum_Icc_succ_top (by omega), Function.update_self,
        Finset.sum_congr rfl hprev, ← hsum, pow_succ, pow_succ]
      dsimp [r]
      ring

end one_add_signedPowTwoSum_iff

/-- **Integers that are one plus a signed sum of powers of two.** An integer $n$ can be written as
$n = 1 + \sum_{j=1}^{k} \lambda_j 2^j$ for some $k \ge 1$ and some
$\lambda_1, \dots, \lambda_k \in \{-1, 1\}$ if and only if $n \equiv 3 \pmod 4$.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Lemma 12 (`jis-2024-24.7.5-lem-12`): an integer `n` can be
written as `1 + ∑_{j=1}^{k} λⱼ * 2^j` for some `k ≥ 1` and coefficients
`λⱼ ∈ {-1, 1}` if and only if `n ≡ 3 [ZMOD 4]`. -/
public theorem one_add_signedPowTwoSum_iff (n : ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃ lam : ℕ → ℤ,
      (∀ j ∈ Finset.Icc 1 k, lam j = -1 ∨ lam j = 1) ∧
      n = 1 + ∑ j ∈ Finset.Icc 1 k, lam j * 2 ^ j) ↔ n ≡ 3 [ZMOD 4] := by
  constructor
  · rintro ⟨k, hk, lam, hlam, hn⟩
    have htail : 4 ∣ ∑ j ∈ Finset.Ioc 1 k, lam j * 2 ^ j := by
      refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
      exact pow_dvd_pow (2 : ℤ) (Finset.mem_Ioc.mp hj).1
    have hsign := hlam 1 (Finset.left_mem_Icc.mpr hk)
    rw [Finset.Icc_eq_cons_Ioc hk, Finset.sum_cons, pow_one] at hn
    change n % 4 = 3 % 4
    rcases hsign with h | h <;> rw [h] at hn <;> omega
  · intro hn
    obtain ⟨q, rfl⟩ := Int.modEq_iff_add_fac.mp hn.symm
    have hbound : (q.natAbs : ℤ) < 2 ^ q.natAbs := by
      exact_mod_cast q.natAbs.lt_two_pow_self
    have hq := Int.natAbs_eq q
    obtain ⟨lam, hlam, hsum⟩ :=
      one_add_signedPowTwoSum_iff.exists_coefficients q.natAbs q (by omega) (by omega)
    exact ⟨q.natAbs + 1, by omega, lam, hlam, by omega⟩

namespace isSignedPowTwoSum_extend

open Finset

/-- Starting with all coefficients equal to `-1`, change the coefficients at offsets in `A`
to `m`. The resulting sum is an affine function of the number with those binary digits. -/
private theorem sum_coefficients (m s t : ℕ) (A : Finset ℕ) (hA : A ⊆ range (t + 1 - s)) :
    (∑ j ∈ Icc s t, (if j - s ∈ A then (m : ℤ) else -1) * 2 ^ j) =
      2 ^ s * (((m : ℤ) + 1) * ↑(∑ i ∈ A, 2 ^ i : ℕ) - (2 ^ (t + 1 - s) - 1)) := by
  have hgeom (l : ℕ) : (∑ i ∈ range l, (2 : ℤ) ^ i) = 2 ^ l - 1 := by
    simpa using geom_sum_mul (2 : ℤ) l
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, pow_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = 2 ^ s * ∑ i ∈ range (t + 1 - s),
        (((m : ℤ) + 1) * (if i ∈ A then 2 ^ i else 0) - 2 ^ i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      split_ifs <;> ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hA, hgeom]

end isSignedPowTwoSum_extend

section

open Finset

/-- **Binary encoding of signed power-of-two sums.** Let `m`, `s` and `t` be natural numbers,
and set `L = t + 1 - s` using truncated natural subtraction. An integer `n` is a signed
power-of-two sum on the exponents `s ≤ j ≤ t`, with coefficients in `{-1, m}`, if and only if
there exists a natural number `k < 2 ^ L` such that
`n = 2 ^ s * ((m + 1) * k - (2 ^ L - 1))` in the integers. The binary digits of `k` select the
exponents with coefficient `m`; `L = 0` also covers the empty interval. -/
public theorem isSignedPowTwoSum_iff_exists_bits {m s t : ℕ} {n : ℤ} :
    IsSignedPowTwoSum m s t n ↔ ∃ k : ℕ, k < 2 ^ (t + 1 - s) ∧
      n = 2 ^ s * (((m : ℤ) + 1) * k - (2 ^ (t + 1 - s) - 1)) := by
  constructor
  · rintro ⟨lam, hlam, hn⟩
    let A := (range (t + 1 - s)).filter fun i => lam (s + i) = (m : ℤ)
    have hA : A ⊆ range (t + 1 - s) := filter_subset _ _
    refine ⟨∑ i ∈ A, 2 ^ i, Nat.geomSum_lt le_rfl (fun i hi => mem_range.mp (hA hi)), ?_⟩
    rw [hn, ← isSignedPowTwoSum_extend.sum_coefficients m s t A hA]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hs, ht⟩ := mem_Icc.mp hj
    have hj' : j - s < t + 1 - s := by omega
    simp only [A, mem_filter, mem_range, hj', true_and, Nat.add_sub_of_le hs]
    rcases hlam j hj with h | h <;> simp [h]
  · rintro ⟨k, hk, hn⟩
    have hA : k.bitIndices.toFinset ⊆ range (t + 1 - s) := by
      intro i hi
      apply mem_range.mpr
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)).trans_lt hk)
    refine ⟨fun j => if j - s ∈ k.bitIndices.toFinset then m else -1, ?_, ?_⟩
    · intro j hj
      by_cases hi : j - s ∈ k.bitIndices.toFinset <;> simp [hi]
    · simpa only [isSignedPowTwoSum_extend.sum_coefficients m s t _ hA,
        sum_toFinset_bitIndices_two_pow] using hn

end

/-- **Interval and congruence characterization of signed power-of-two sums.** Let $m \ge 1$ and
$s \le t$ be natural numbers and put $L = t - s + 1$. An integer $n$ can be written as
$\sum_{j=s}^{t} \lambda_j 2^j$ with every $\lambda_j \in \{-1, m\}$ if and only if
$-2^s (2^L - 1) \le n \le 2^s m (2^L - 1)$ and $n \equiv -2^s (2^L - 1) \pmod{2^s (m + 1)}$.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Lemma 7 (`jis-2024-24.7.5-lem-7`): for `0 ≤ s ≤ t` and
`m ≥ 1`, the integers of the form `∑_{j=s}^{t} λⱼ * 2^j` with
`λⱼ ∈ {-1, m}` are precisely the integers `n` in the interval
`[-2^s * (2^{t-s+1} - 1), 2^s * m * (2^{t-s+1} - 1)]` satisfying
`n ≡ -2^s * (2^{t-s+1} - 1) [ZMOD 2^s * (m + 1)]`. -/
public theorem isSignedPowTwoSum_iff (m s t : ℕ) (hm : 1 ≤ m)
    (hst : s ≤ t) (n : ℤ) :
    IsSignedPowTwoSum m s t n ↔
      -(2 : ℤ) ^ s * (2 ^ (t - s + 1) - 1) ≤ n ∧
      n ≤ 2 ^ s * (m : ℤ) * (2 ^ (t - s + 1) - 1) ∧
      n ≡ -(2 : ℤ) ^ s * (2 ^ (t - s + 1) - 1) [ZMOD 2 ^ s * ((m : ℤ) + 1)] := by
  let L := t - s + 1
  let lo := -(2 : ℤ) ^ s * (2 ^ L - 1)
  let step := (2 : ℤ) ^ s * ((m : ℤ) + 1)
  have hstep : 0 < step :=
    mul_pos (pow_pos (by decide) _) (add_pos (Int.natCast_pos.mpr hm) zero_lt_one)
  have hsum (k : ℤ) :
      2 ^ s * (((m : ℤ) + 1) * k - (2 ^ L - 1)) = lo + step * k := by
    dsimp [lo, step]
    ring
  have htop : 2 ^ s * (m : ℤ) * (2 ^ L - 1) = lo + step * (2 ^ L - 1) := by
    dsimp [lo, step]
    ring
  rw [isSignedPowTwoSum_iff_exists_bits,
    show t + 1 - s = L by dsimp [L]; omega]
  change (∃ k : ℕ, k < 2 ^ L ∧ n = _) ↔
    lo ≤ n ∧ n ≤ 2 ^ s * (m : ℤ) * (2 ^ L - 1) ∧ n ≡ lo [ZMOD step]
  simp only [hsum, htop]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : (k : ℤ) < 2 ^ L := by exact_mod_cast hk
    refine ⟨le_add_of_nonneg_right (mul_nonneg hstep.le (Int.natCast_nonneg k)), ?_, ?_⟩
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (by omega) hstep.le) lo
    · exact (Int.modEq_iff_add_fac.mpr ⟨(k : ℤ), rfl⟩).symm
  · rintro ⟨hlo, hhi, hmod⟩
    obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hmod.symm
    have hk0 : 0 ≤ k := by simpa [hstep] using hlo
    have hk : k ≤ 2 ^ L - 1 :=
      (mul_le_mul_iff_right₀ hstep).mp (le_of_add_le_add_left hhi)
    lift k to ℕ using hk0
    exact ⟨k, by exact_mod_cast (show (k : ℤ) < 2 ^ L by omega), rfl⟩

/-- **Extending a signed power-of-two sum to a longer range.** Let $m \ge 1$, $s$, $t$ and $\alpha$
be natural numbers, let $\beta = \nu_2(m + 1)$ be the exponent of $2$ in $m + 1$, and suppose that
$s + \beta \le t + 1$ and $2^\alpha \equiv 1 \pmod{(m + 1)/2^\beta}$. If an integer $n$ can be
written as $\sum_{j=s}^{t} \lambda_j 2^j$ with every $\lambda_j \in \{-1, m\}$, then $n$ can also be
written as $\sum_{j=s}^{t+\alpha} \mu_j 2^j$ with every $\mu_j \in \{-1, m\}$.

The source's hypothesis $t \ge s + \beta - 1$ is written as $s + \beta \le t + 1$ to cover the
case $\beta = 0$.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Corollary 8 (`jis-2024-24.7.5-cor-8`): fix `m ≥ 1` and let
`β = ν₂(m + 1)`. If `n` is a signed power-of-two sum over `[s, t]` with
`t ≥ s + β - 1`, then `n` is also expressible over `[s, t + α]` whenever
`2^α ≡ 1 [(m + 1) / 2^β]`. -/
public theorem isSignedPowTwoSum_extend (m s t α : ℕ) (hm : 1 ≤ m)
    (hβ : s + (m + 1).factorization 2 ≤ t + 1)
    (hα : 2 ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)])
    (n : ℤ) (h : IsSignedPowTwoSum m s t n) :
    IsSignedPowTwoSum m s (t + α) n := by
  let L := t + 1 - s
  have hlen : t + α + 1 - s = L + α := by dsimp [L]; omega
  have hval : (m + 1).factorization 2 ≤ L := by dsimp [L]; omega
  have hmod : 1 ≡ 2 ^ α [MOD ordCompl[2] (m + 1)] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [Int.natCast_ediv, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      using hα.symm
  have hdvd : m + 1 ∣ 2 ^ (L + α) - 2 ^ L := by
    calc
      m + 1 = ordProj[2] (m + 1) * ordCompl[2] (m + 1) :=
        (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
      _ ∣ 2 ^ L * (2 ^ α - 1) :=
        Nat.mul_dvd_mul (pow_dvd_pow 2 hval) ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmod)
      _ = _ := by rw [pow_add, Nat.mul_sub, Nat.mul_one]
  -- Adding d to the encoded binary integer offsets the change in the all-negative sum.
  obtain ⟨d, hd⟩ := hdvd
  have hstep : (m + 1) * d + 2 ^ L = 2 ^ (L + α) := by
    rw [← hd]
    exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.le_add_right L α))
  have hstepZ : ((m : ℤ) + 1) * d + 2 ^ L = 2 ^ (L + α) := by exact_mod_cast hstep
  obtain ⟨k, hk, hn⟩ := isSignedPowTwoSum_iff_exists_bits.mp h
  change k < 2 ^ L at hk
  apply isSignedPowTwoSum_iff_exists_bits.mpr
  rw [hlen]
  refine ⟨k + d, ?_, ?_⟩
  · have : d ≤ (m + 1) * d := Nat.le_mul_of_pos_left d (hm.trans (Nat.le_succ m))
    omega
  · rw [hn, Nat.cast_add, ← hstepZ]
    ring

section

open Finset

-- The odd-prime layer omits the top divisor; the pure powers omit one.
private theorem properDivisors_erase_one_two_pow_mul_prime {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ((2 ^ k * p : ℕ).properDivisors.erase 1) =
      (Icc 1 k).image (2 ^ ·) ∪ (Icc 0 (k - 1)).image (p * 2 ^ ·) := by
  have pow_pos_two (j : ℕ) : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  have pow_lt (j : ℕ) (hj : j < k) : (2 : ℕ) ^ j < 2 ^ k :=
    Nat.pow_lt_pow_right (by decide) hj
  ext d
  simp only [mem_erase, Nat.mem_properDivisors, mem_union, mem_image, mem_Icc]
  constructor
  · rintro ⟨hd1, hd, hlt⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
    rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
    · refine Or.inl ⟨j, ⟨?_, hj⟩, by simp⟩
      by_contra! h
      exact hd1 (by simp [show j = 0 by omega])
    · refine Or.inr ⟨j, ⟨Nat.zero_le _, ?_⟩, Nat.mul_comm _ _⟩
      have hjk : j ≠ k := by intro h; subst j; exact (lt_irrefl _) hlt
      omega
  · rintro (⟨j, ⟨hj1, hjk⟩, rfl⟩ | ⟨j, ⟨-, hjk⟩, rfl⟩)
    · have hjpos : 1 < (2 : ℕ) ^ j := by
        simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < j by omega)
      refine ⟨hjpos.ne', (pow_dvd_pow 2 hjk).trans (dvd_mul_right _ _), ?_⟩
      exact (Nat.pow_le_pow_right (by decide) hjk).trans_lt
        (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos_two k))
    · refine ⟨?_, ?_, ?_⟩
      · exact ne_of_gt (hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (pow_pos_two j)))
      · rw [Nat.mul_comm p]
        exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 (show j ≤ k by omega)) p
      · rw [Nat.mul_comm (2 ^ k)]
        exact Nat.mul_lt_mul_of_pos_left (pow_lt j (by omega)) hp.pos

private theorem isSPerfect_two_pow_mul_prime_iff_layers {m p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    IsSPerfect {-1, (m : ℤ)} (2 ^ k * p) ↔
      ∃ A B : ℤ, IsSignedPowTwoSum m 1 k A ∧ IsSignedPowTwoSum m 0 (k - 1) B ∧
        (2 : ℤ) ^ k * p = 1 + A + p * B := by
  let L := (Icc 1 k).image ((2 : ℕ) ^ ·)
  let R := (Icc 0 (k - 1)).image (p * (2 : ℕ) ^ ·)
  have hn : 1 < 2 ^ k * p :=
    hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hpnd (j : ℕ) : ¬p ∣ (2 : ℕ) ^ j := fun h =>
    ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).elim hp.ne_one hp2
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro d hdL hdR
    obtain ⟨i, -, rfl⟩ := mem_image.mp hdL
    obtain ⟨j, -, h⟩ := mem_image.mp hdR
    exact hpnd i (h ▸ dvd_mul_right p (2 ^ j))
  have hsum (c : ℕ → ℤ) :
      ∑ d ∈ L ∪ R, c d * (d : ℤ) =
        (∑ j ∈ Icc 1 k, c (2 ^ j) * (2 : ℤ) ^ j) +
          p * ∑ j ∈ Icc 0 (k - 1), c (p * 2 ^ j) * (2 : ℤ) ^ j := by
    rw [sum_union hdis]
    dsimp only [L, R]
    have hpow := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
    rw [sum_image (fun _ _ _ _ h => hpow h),
      sum_image (fun _ _ _ _ h => hpow (Nat.mul_left_cancel hp.pos h)), mul_sum]
    push_cast
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hcast : (2 ^ k * (p : ℤ)).natAbs = 2 ^ k * p := by simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [isSPerfect_iff, hcast, properDivisors_erase_one_two_pow_mul_prime hp hk]
  constructor
  · rintro ⟨-, c, hc, heq⟩
    rw [hsum] at heq
    refine ⟨_, _, ⟨fun j => c (2 ^ j), ?_, rfl⟩, ⟨fun j => c (p * 2 ^ j), ?_, rfl⟩,
      by simpa only [add_assoc] using heq⟩
    · exact fun j hj => by simpa using hc _ (mem_union_left _ (mem_image_of_mem _ hj))
    · exact fun j hj => by simpa using hc _ (mem_union_right _ (mem_image_of_mem _ hj))
  · rintro ⟨A, B, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, heq⟩
    let c (d : ℕ) := if p ∣ d then b (d.factorization 2) else a (d.factorization 2)
    have hca (j : ℕ) : c (2 ^ j) = a j := by
      simp only [c, ite_eq_right (hpnd j), Nat.factorization_pow_self Nat.prime_two]
    have hpnd' : ¬2 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by decide) hp2.symm
    have hcb (j : ℕ) : c (p * 2 ^ j) = b j := by
      dsimp only [c]
      rw [ite_eq_left (dvd_mul_right _ _),
        Nat.factorization_mul_apply_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hpnd'),
        Nat.factorization_eq_zero_of_not_dvd hpnd', zero_add,
        Nat.factorization_pow_self Nat.prime_two]
    refine ⟨hn, c, ?_, ?_⟩
    · intro d hd
      rcases mem_union.mp hd with h | h
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        simpa [hca] using ha j hj
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        simpa [hcb] using hb j hj
    · rw [hsum]
      simpa only [hca, hcb, add_assoc] using heq

private theorem isSPerfect_two_pow_mul_prime_modEq {m p k : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (h : IsSPerfect {-1, (m : ℤ)} (2 ^ k * p)) :
    ((2 : ℤ) ^ (k + 1) - 1) * (p + 1) ≡ 2 [ZMOD (m : ℤ) + 1] := by
  obtain ⟨A, B, hA, hB, heq⟩ := (isSPerfect_two_pow_mul_prime_iff_layers hp hp2 hk).mp h
  have hA' : A ≡ -2 * (2 ^ k - 1) [ZMOD (m : ℤ) + 1] := by
    simpa only [show k - 1 + 1 = k by omega, pow_one] using
      ((isSignedPowTwoSum_iff m 1 k hm hk A).mp hA).2.2.of_dvd (dvd_mul_left _ _)
  have hB' : B ≡ -(2 ^ k - 1) [ZMOD (m : ℤ) + 1] := by
    simpa only [Nat.sub_zero, show k - 1 + 1 = k by omega, pow_zero, neg_one_mul, one_mul] using
      ((isSignedPowTwoSum_iff m 0 (k - 1) hm (Nat.zero_le _) B).mp hB).2.2
  have hh := Int.ModEq.refl (n := (m : ℤ) + 1) 1 |>.add hA' |>.add (hB'.mul_left p)
  rw [← heq] at hh
  have hh' := hh.sub (Int.ModEq.refl (n := (m : ℤ) + 1) (1 + -2 * (2 ^ k - 1) + p * -(2 ^ k - 1)))
  convert hh'.add (Int.ModEq.refl 2) using 1
  · rw [pow_succ]
    ring
  · ring

private theorem two_pow_gap_modEq {m p k α : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (h : IsSPerfect {-1, (m : ℤ)} (2 ^ k * p))
    (h' : IsSPerfect {-1, (m : ℤ)} (2 ^ (k + α) * p)) :
    2 ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)] := by
  let q := ordCompl[2] (m + 1)
  have hq : (q : ℤ) = ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ) := by
    simp only [q, Int.natCast_ediv, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hdiv : (q : ℤ) ∣ (m : ℤ) + 1 := by
    exact_mod_cast Nat.ordCompl_dvd (m + 1) 2
  have cast_rel (i : ℕ) (hi : 1 ≤ i) (he : IsSPerfect {-1, (m : ℤ)} (2 ^ i * p)) :
      ((2 : ZMod q) ^ (i + 1) - 1) * (p + 1) = 2 := by
    have he' := (isSPerfect_two_pow_mul_prime_modEq hm hp hp2 hi he).of_dvd hdiv
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      Int.cast_one, Int.cast_ofNat] using (ZMod.intCast_eq_intCast_iff _ _ q).mpr he'
  -- Two is a unit modulo the odd part, and the first presentation makes p + 1 a unit.
  have hu : IsUnit (2 : ZMod q) := by
    exact (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_ordCompl Nat.prime_two (by omega))
  have hrel := cast_rel k hk h
  have hrel' := cast_rel (k + α) (by omega) h'
  have hv : IsUnit ((p : ZMod q) + 1) := by
    have hab : IsUnit (((2 : ZMod q) ^ (k + 1) - 1) * (p + 1)) := hrel.symm ▸ hu
    exact isUnit_of_mul_isUnit_right hab
  have heq : ((p : ZMod q) + 1) * (2 ^ (k + 1) * 2 ^ α) =
      ((p : ZMod q) + 1) * (2 ^ (k + 1) * 1) := by
    rw [show k + α + 1 = k + 1 + α by omega, pow_add] at hrel'
    linear_combination hrel' - hrel
  have hout := (hu.pow (k + 1)).mul_left_cancel (hv.mul_left_cancel heq)
  rw [← hq]
  exact (ZMod.intCast_eq_intCast_iff _ _ q).mp (by simpa only [Int.cast_pow, Int.cast_ofNat,
    Int.cast_one] using hout)

private theorem isSPerfect_two_pow_mul_prime_extend {m p k α : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hp2 : p ≠ 2) (hβ : (m + 1).factorization 2 ≤ k)
    (h : IsSPerfect {-1, (m : ℤ)} (2 ^ k * p))
    (hα : 2 ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)]) :
    IsSPerfect {-1, (m : ℤ)} (2 ^ (k + α) * p) := by
  have hk : 1 ≤ k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    simp only [hk0, pow_zero, one_mul] at h
    exact (not_isSPerfect_prime _ hp) h
  obtain ⟨A, B, hA, hB, heq⟩ := (isSPerfect_two_pow_mul_prime_iff_layers hp hp2 hk).mp h
  -- The first layer stays fixed; the second absorbs the increase in the power of two.
  let δ : ℤ := 2 ^ (k + α) - 2 ^ k
  have hδ : 0 ≤ δ := sub_nonneg.mpr (pow_le_pow_right₀ (by decide) (Nat.le_add_right k α))
  have hdvd : (m : ℤ) + 1 ∣ δ := by
    change 2 ^ α ≡ 1 [ZMOD (ordCompl[2] (m + 1) : ℤ)] at hα
    have hfactor := congrArg (fun n : ℕ => (n : ℤ)) (Nat.ordProj_mul_ordCompl_eq_self (m + 1) 2)
    push_cast at hfactor
    have hd : (ordCompl[2] (m + 1) : ℤ) ∣ 2 ^ α - 1 := Int.modEq_iff_dvd.mp hα.symm
    rw [← hfactor, show δ = 2 ^ k * (2 ^ α - 1) by dsimp [δ]; rw [pow_add]; ring]
    exact mul_dvd_mul (pow_dvd_pow 2 hβ) hd
  have hB' : IsSignedPowTwoSum m 0 (k + α - 1) (B + δ) := by
    obtain ⟨hlo, hhi, hmod⟩ := (isSignedPowTwoSum_iff m 0 (k - 1) hm (Nat.zero_le _) B).mp hB
    apply (isSignedPowTwoSum_iff m 0 (k + α - 1) hm (Nat.zero_le _) _).mpr
    simp only [Nat.sub_zero, show k - 1 + 1 = k by omega,
      show k + α - 1 + 1 = k + α by omega, pow_zero, neg_one_mul, one_mul] at hlo hhi hmod ⊢
    refine ⟨?_, ?_, ?_⟩
    · dsimp [δ] at hδ ⊢
      omega
    · have hle := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m by exact_mod_cast hm) hδ
      calc
        B + δ ≤ m * (2 ^ k - 1) + m * δ :=
          add_le_add hhi (by simpa only [one_mul] using hle)
        _ = _ := by
          dsimp [δ]
          ring
    · rw [Int.modEq_iff_dvd] at hmod ⊢
      convert dvd_sub hmod (dvd_add hdvd hdvd) using 1
      dsimp [δ]
      ring
  refine (isSPerfect_two_pow_mul_prime_iff_layers hp hp2 (by omega)).mpr
    ⟨A, B + δ, isSignedPowTwoSum_extend m 1 k α hm (by omega) hα A hA, hB', ?_⟩
  dsimp [δ]
  linear_combination heq

/-- Characterization of `{-1, m}`-perfect numbers of the form `2^k p` along
powers of two, for `m ≥ 1`: with `β = ν₂(m + 1)`, if `2^k p` and `2^(k+α) p` are both
`{-1, m}`-perfect (`p` an odd prime, `k, α ≥ 1`) then
`2^α ≡ 1 [(m + 1) / 2^β]`; conversely, if `2^k p` is `{-1, m}`-perfect with
`k ≥ β` then so is `2^(k+α) p` whenever `2^α ≡ 1 [(m + 1) / 2^β]`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Theorem 9 (`jis-2024-24.7.5-thm-9`). The converse is stated
for every `α : ℕ` (the case `α = 0` is trivial). -/
public theorem isSPerfect_neg_one_two_pow_mul_prime_iff (m : ℕ) (hm : 1 ≤ m)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (∀ k α : ℕ, 1 ≤ k → 1 ≤ α →
      IsSPerfect {-1, (m : ℤ)} (2 ^ k * p) → IsSPerfect {-1, (m : ℤ)} (2 ^ (k + α) * p) →
      2 ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)]) ∧
    (∀ k α : ℕ, (m + 1).factorization 2 ≤ k →
      IsSPerfect {-1, (m : ℤ)} (2 ^ k * p) →
      2 ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)] →
      IsSPerfect {-1, (m : ℤ)} (2 ^ (k + α) * p)) := by
  constructor
  · intro k α hk _ h h'
    exact two_pow_gap_modEq hm hp hp2 hk h h'
  · intro k α hβ h hα
    exact isSPerfect_two_pow_mul_prime_extend hm hp hp2 hβ h hα

private theorem pow_two_repeat_congr {m α : ℕ} (hαβ : (m + 1).factorization 2 < α)
    (hα : (2 : ℤ) ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)])
    (t : ℕ) : (2 * ((m : ℤ) + 1)) ∣ (2 : ℤ) ^ α * ((2 ^ α) ^ t - 1) := by
  change (2 : ℤ) ^ α ≡ 1 [ZMOD (ordCompl[2] (m + 1) : ℤ)] at hα
  have hd : (ordCompl[2] (m + 1) : ℤ) ∣ ((2 : ℤ) ^ α) ^ t - 1 := by
    simpa only [one_pow] using Int.modEq_iff_dvd.mp (hα.symm.pow t)
  have hfactor := congrArg (fun n : ℕ => (n : ℤ)) (Nat.ordProj_mul_ordCompl_eq_self (m + 1) 2)
  push_cast at hfactor
  rw [← hfactor, ← mul_assoc, mul_comm 2 ((2 : ℤ) ^ _), ← pow_succ]
  exact mul_dvd_mul (pow_dvd_pow 2 hαβ) hd

/-- Construction of `{-1, m}`-perfect numbers `2^k p` for `m ≥ 1`: with `β = ν₂(m + 1)`
and `α > β` such that `2^α ≡ 1 [(m + 1) / 2^β]`, every prime
`p ≡ 2 (2^(α+1) - 1) - 1 [2 (m + 1)]` has `2^k p` `{-1, m}`-perfect for some
`k ≥ α`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Theorem 10 (`jis-2024-24.7.5-thm-10`). -/
public theorem exists_isSPerfect_neg_one_two_pow_mul_prime (m α p : ℕ) (hm : 1 ≤ m)
    (hαβ : (m + 1).factorization 2 < α)
    (hα : 2 ^ α ≡ 1 [ZMOD ((m + 1) / 2 ^ ((m + 1).factorization 2) : ℤ)])
    (hp : p.Prime) (hpmod : (p : ℤ) ≡ 2 * (2 ^ (α + 1) - 1) - 1 [ZMOD 2 * ((m : ℤ) + 1)]) :
    ∃ k, α ≤ k ∧ IsSPerfect {-1, (m : ℤ)} (2 ^ k * p) := by
  let u : ℤ := 2 ^ α
  let N := 2 * u - 1
  let M := 2 * ((m : ℤ) + 1)
  have ha : 1 ≤ α := by omega
  have hu : 1 ≤ u := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hpmod' : (p : ℤ) ≡ 2 * N - 1 [ZMOD M] := by
    simpa only [N, u, M, pow_succ, mul_comm (2 : ℤ) (2 ^ α)] using hpmod
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hpmod'.symm
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hc
    change (2 : ℤ) = 2 * N - 1 + 2 * ((m : ℤ) + 1) * c at hc
    rw [mul_assoc] at hc
    omega
  obtain ⟨s, hs⟩ : M ∣ u * (u - 1) := by
    simpa only [pow_one] using pow_two_repeat_congr hαβ hα 1
  -- Increasing the exponent by a multiple of α keeps the power congruent modulo M.
  -- Choose it large enough for both signed sums to lie in their allowed intervals.
  let t : ℕ := (2 ^ (α + 1)) * p + 2
  let k := α + α * t
  let K : ℤ := 2 ^ k
  have hak : α ≤ k := Nat.le_add_right ..
  have hkt : t ≤ k := by
    have hh : t ≤ α * t := by simpa using Nat.mul_le_mul_right t ha
    dsimp [k]; omega
  have hle : ((2 : ℤ) ^ (α + 1)) * p + 2 ≤ K := by
    have hnat : t ≤ 2 ^ k := hkt.trans (Nat.lt_two_pow_self.le)
    dsimp only [t] at hnat
    dsimp only [K]
    exact_mod_cast hnat
  rw [pow_succ] at hle
  change u * 2 * p + 2 ≤ K at hle
  have hK : 1 ≤ K := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have hdiff : M ∣ K - u := by
    simpa only [K, k, pow_add, pow_mul, u, mul_sub, mul_one] using pow_two_repeat_congr hαβ hα t
  obtain ⟨v, hv⟩ := hdiff
  refine ⟨k, hak, (isSPerfect_two_pow_mul_prime_iff_layers hp hp2 (ha.trans hak)).mpr ?_⟩
  refine ⟨N * p - 1, K - N, ?_, ?_, ?_⟩
  · apply (isSignedPowTwoSum_iff m 1 k hm (ha.trans hak) _).mpr
    simp only [show k - 1 + 1 = k by omega, pow_one]
    change -(2 : ℤ) * (K - 1) ≤ N * p - 1 ∧ N * p - 1 ≤ 2 * m * (K - 1) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [N]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ (p : ℤ))]
    · dsimp only [N]; nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hK)]
    · apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      change M ∣ N * p - 1 - -2 * (K - 1)
      refine ⟨N * c + 8 * s + 2 * v, ?_⟩
      dsimp only [N] at hc ⊢
      linear_combination (2 * u - 1) * hc + 8 * hs + 2 * hv
  · apply (isSignedPowTwoSum_iff m 0 (k - 1) hm (Nat.zero_le _) _).mpr
    simp only [Nat.sub_zero, show k - 1 + 1 = k by omega, pow_zero, neg_one_mul, one_mul]
    change -(K - 1) ≤ K - N ∧ K - N ≤ m * (K - 1) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [N]; nlinarith [mul_nonneg (by omega : 0 ≤ u) (sub_nonneg.mpr hp')]
    · dsimp only [N]; nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hK)]
    · apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      refine ⟨4 * v, ?_⟩
      dsimp only [M] at hv
      dsimp only [N]; linear_combination 2 * hv
  · change K * p = 1 + (N * p - 1) + p * (K - N)
    ring

end

end MetaMathlibExt
