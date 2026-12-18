/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAllAveragesIntegralOfDvdQ
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Period and average sets when `P = Q + 1`

For a nondegenerate Lucas pair with `P = Q + 1`, the Lucas sequence satisfies
`U (n + 1) = Q * U n + 1`, so `U n = 1 + Q + ⋯ + Q ^ (n - 1)`. This module proves the statements
about the period set `S(U)`, the average set `S'(U)` and integral averages in this case.

## Implementation notes

Write `B n` for `U 1 + ⋯ + U n`. For an odd `n` in `S(U)`, `n ∣ B n` is checked one prime power
`ℓ ^ k ∣ n` at a time. If `ℓ ∤ Q - 1`, then `ℓ ^ k ∣ B n` follows from `n ∣ U n` and the identity
`(Q - 1) * B n = Q * U n - n`. If `ℓ ∣ Q - 1`, then `U m ≡ m (mod ℓ)` for every `m`, and, as `ℓ`
is odd, the block formula `B (a * b) = a * ∑ r < b, U (a * r) + B a * ∑ r < b, Q ^ (a * r)`
gives `ℓ ^ k ∣ B (ℓ ^ k * m)` for every `m`, by induction on `k`. By Fermat's little theorem, the
least prime factor of an `n > 1` with `n ∣ U n` divides `Q - 1`; this gives `S(U) = {1}` for
`P = 3` and excludes every `n > 1` from `S'(U)` for `P = 2 + 2 ^ k`. Even moduli are excluded
from `S'(U)` by `lucasU_sum_not_dvd_of_p_zero_mod_four` and
`lucasU_sum_not_dvd_of_p_two_mod_four`. The period clause is
`lucasUPeriod_eq_restricted_of_p_eq_q_add_one`, the equality `S(U) = T(U)` is
`lucasPeriodSet_eq_lucasIndexDivisibleSet`, and the clause for divisors of `Q` uses
`lucasAllAveragesIntegral_of_dvd_q`.

## References

* [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear
  Recurrences* (Theorem 2.26, pp. 30–31, and its proof, pp. 39–40)][krizek2024periodlengths]
-/

namespace MetaMathlibExt

-- A nondegenerate pair with `P = Q + 1` has roots `Q` and `1`, so `Q` is not a root of unity.
private theorem q_ne_one_and_ne_neg_one_of_p_eq_q_add_one (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = params.q + 1) :
    params.q ≠ 1 ∧ params.q ≠ -1 := by
  have h := hnd.2 params.q 1 (by rw [hp]; push_cast; ring) (by ring)
  rw [div_one] at h
  refine ⟨fun hq => h ?_, fun hq => h ?_⟩
  · rw [hq, Int.cast_one]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩
  · rw [hq, Int.cast_neg, Int.cast_one]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩

-- An odd prime `ℓ` divides `0 + 1 + ⋯ + (ℓ - 1)`.
private theorem dvd_sum_range_id_of_odd {ℓ : ℕ} (hodd : Odd ℓ) :
    (ℓ : ℤ) ∣ ∑ r ∈ Finset.range ℓ, (r : ℤ) := by
  obtain ⟨c, rfl⟩ := hodd
  have h : ∑ r ∈ Finset.range (2 * c + 1), r = (2 * c + 1) * c := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
    rw [Finset.sum_range_id_mul_two, show 2 * c + 1 - 1 = 2 * c by omega]
    ring
  have hcast : ∑ r ∈ Finset.range (2 * c + 1), (r : ℤ) =
      ((∑ r ∈ Finset.range (2 * c + 1), r : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast, h]
  push_cast
  exact dvd_mul_right _ _

section FirstOrder

variable (params : LucasSequenceParams)
  (hstep : ∀ k, lucasU params (k + 1) = params.q * lucasU params k + 1)
include hstep

-- With `U (k + 1) = Q U k + 1`, `U (x + y) = U x + Q ^ x U y`.
private theorem lucasU_add_of_step (x y : ℕ) :
    lucasU params (x + y) = lucasU params x + params.q ^ x * lucasU params y := by
  induction x with
  | zero => simp [lucasU_zero]
  | succ x ih =>
    rw [show x + 1 + y = x + y + 1 by omega, hstep, ih, hstep, pow_succ]
    ring

-- `Q - 1` divides `U m - m`, since `U m` is a sum of `m` powers of `Q`.
private theorem sub_one_dvd_lucasU_sub_of_step (m : ℕ) :
    params.q - 1 ∣ lucasU params m - m := by
  induction m with
  | zero => simp [lucasU_zero]
  | succ m ih =>
    rw [hstep]
    have h : params.q * lucasU params m + 1 - ((m + 1 : ℕ) : ℤ) =
        (params.q - 1) * lucasU params m + (lucasU params m - m) := by
      push_cast
      ring
    rw [h]
    exact dvd_add (dvd_mul_right _ _) ih

-- Adding a block of `a` terms after the first `N` terms.
private theorem sum_Icc_add_of_step (N a : ℕ) :
    ∑ i ∈ Finset.Icc 1 (N + a), lucasU params i =
      ∑ i ∈ Finset.Icc 1 N, lucasU params i + a * lucasU params N +
        params.q ^ N * ∑ i ∈ Finset.Icc 1 a, lucasU params i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega), Nat.add_assoc,
      lucasU_add_of_step params hstep N (a + 1)]
    push_cast
    ring

-- The sum of the first `a * b` terms, as `b` blocks of `a` terms.
private theorem sum_Icc_mul_of_step (a b : ℕ) :
    ∑ i ∈ Finset.Icc 1 (a * b), lucasU params i =
      a * ∑ r ∈ Finset.range b, lucasU params (a * r) +
        (∑ i ∈ Finset.Icc 1 a, lucasU params i) *
          ∑ r ∈ Finset.range b, params.q ^ (a * r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_Icc_add_of_step params hstep, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

-- For an odd prime power `ℓ ^ k` with `ℓ ∣ Q - 1`, `ℓ ^ k ∣ U 1 + ⋯ + U (ℓ ^ k)`.
private theorem prime_pow_dvd_sum_Icc_prime_pow_of_step {ℓ : ℕ} (hodd : Odd ℓ)
    (hℓ : (ℓ : ℤ) ∣ params.q - 1) (k : ℕ) :
    (ℓ : ℤ) ^ k ∣ ∑ i ∈ Finset.Icc 1 (ℓ ^ k), lucasU params i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hX : (ℓ : ℤ) ∣ ∑ r ∈ Finset.range ℓ, lucasU params (ℓ ^ k * r) := by
      have hsplit : ∑ r ∈ Finset.range ℓ, lucasU params (ℓ ^ k * r) =
          ∑ r ∈ Finset.range ℓ, (lucasU params (ℓ ^ k * r) - ((ℓ ^ k * r : ℕ) : ℤ)) +
            (ℓ : ℤ) ^ k * ∑ r ∈ Finset.range ℓ, (r : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast
        ring
      rw [hsplit]
      exact dvd_add
        (Finset.dvd_sum fun r _ => hℓ.trans (sub_one_dvd_lucasU_sub_of_step params hstep _))
        (dvd_mul_of_dvd_right (dvd_sum_range_id_of_odd hodd) _)
    have hY : (ℓ : ℤ) ∣ ∑ r ∈ Finset.range ℓ, params.q ^ (ℓ ^ k * r) := by
      have hsplit : ∑ r ∈ Finset.range ℓ, params.q ^ (ℓ ^ k * r) =
          ∑ r ∈ Finset.range ℓ, (params.q ^ (ℓ ^ k * r) - 1) + ℓ := by
        rw [Finset.sum_sub_distrib]
        simp
      rw [hsplit]
      refine dvd_add (Finset.dvd_sum fun r _ => hℓ.trans ?_) dvd_rfl
      simpa using sub_dvd_pow_sub_pow params.q 1 (ℓ ^ k * r)
    rw [show ℓ ^ (k + 1) = ℓ ^ k * ℓ from pow_succ ℓ k, sum_Icc_mul_of_step params hstep, pow_succ]
    push_cast
    exact dvd_add (mul_dvd_mul_left _ hX) (mul_dvd_mul ih hY)

-- For an odd prime `ℓ ∣ Q - 1`, `ℓ ^ k ∣ U 1 + ⋯ + U (ℓ ^ k * m)` for every `m`.
private theorem prime_pow_dvd_sum_Icc_mul_of_step {ℓ : ℕ} (hodd : Odd ℓ)
    (hℓ : (ℓ : ℤ) ∣ params.q - 1) (k m : ℕ) :
    (ℓ : ℤ) ^ k ∣ ∑ i ∈ Finset.Icc 1 (ℓ ^ k * m), lucasU params i := by
  rw [sum_Icc_mul_of_step params hstep]
  push_cast
  exact dvd_add (dvd_mul_right _ _)
    (dvd_mul_of_dvd_left (prime_pow_dvd_sum_Icc_prime_pow_of_step params hstep hodd hℓ k) _)

end FirstOrder

-- An odd `n` with `n ∣ U n` divides `U 1 + ⋯ + U n`.
private theorem dvd_sum_Icc_of_odd_of_p_eq_q_add_one (params : LucasSequenceParams)
    (hp : params.p = params.q + 1)
    (hstep : ∀ k, lucasU params (k + 1) = params.q * lucasU params k + 1) (n : ℕ)
    (hodd : Odd n) (hdvd : (n : ℤ) ∣ lucasU params n) :
    (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
  have hmul : (n : ℤ) ∣ (params.q - 1) * ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
    rw [(lucasU_sum_formula params n).2 (by rw [hp]; ring), hstep, add_sub_cancel_right]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd _) dvd_rfl
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hℓodd : Odd ℓ := hodd.of_dvd_nat ((dvd_pow_self ℓ hkpos.ne').trans hk)
  rw [← Int.natCast_dvd]
  push_cast
  by_cases hℓq : (ℓ : ℤ) ∣ params.q - 1
  · obtain ⟨m, rfl⟩ := hk
    exact prime_pow_dvd_sum_Icc_mul_of_step params hstep hℓodd hℓq k m
  · have hcop : IsCoprime (ℓ : ℤ) (params.q - 1) :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hℓ)).mpr hℓq
    have hk' : (ℓ : ℤ) ^ k ∣ (n : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.mpr hk
    exact hcop.pow_left.dvd_of_dvd_mul_left (hk'.trans hmul)

-- The least prime factor of an `n > 1` with `n ∣ U n` divides `Q - 1`.
private theorem minFac_dvd_q_sub_one_of_dvd_lucasU (params : LucasSequenceParams)
    (hgeom : ∀ n, (params.q - 1) * lucasU params n = params.q ^ n - 1) (n : ℕ) (hn : 1 < n)
    (hdvd : (n : ℤ) ∣ lucasU params n) :
    (n.minFac : ℤ) ∣ params.q - 1 := by
  have hℓ : n.minFac.Prime := Nat.minFac_prime (by omega)
  have := Fact.mk hℓ
  have hdvd' : (n.minFac : ℤ) ∣ params.q ^ n - 1 := by
    rw [← hgeom]
    exact dvd_mul_of_dvd_right ((Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd n)).trans hdvd) _
  have hpow : (params.q : ZMod n.minFac) ^ n = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n.minFac).mpr hdvd'
    push_cast at h
    exact sub_eq_zero.mp h
  have hne : (params.q : ZMod n.minFac) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hord : orderOf (params.q : ZMod n.minFac) = 1 := by
    have hcop : n.Coprime (n.minFac - 1) :=
      Nat.coprime_of_lt_minFac (by have := hℓ.two_le; omega) (by have := hℓ.two_le; omega)
    have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne))
    rwa [hcop.gcd_eq_one, Nat.dvd_one] at h
  rw [orderOf_eq_one_iff] at hord
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 params.q n.minFac).mp (by simpa using hord.symm)

/-- **Period and average sets when $P = Q + 1$.** Let $P$ and $Q \ne 0$ be integers forming a
nondegenerate Lucas pair with $P = Q + 1$, so that the roots of $x^2 - Px + Q$ are $Q$ and $1$,
and let $U$ be the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and
$U_{k+2} = P U_{k+1} - Q U_k$. Write $\pi_U(n)$ for the period of $U$ modulo $n$, $\rho_U(n)$ for
the least $s > 0$ with $n \mid U_s$ and $U_{s+1}$ coprime to $n$, $S(U)$ for the set of positive
integers $n$ coprime to $Q$ with $\pi_U(n) \mid n$, $S'(U)$ for the set of $n \in S(U)$ with
$n \mid U_1 + \dots + U_n$, and $T(U)$ for the set of positive integers $n$ coprime to $Q$ with
$n \mid U_n$. Say that a natural number $x$ has integral averages if $x \mid w_1 + \dots + w_x$
for every integer sequence $(w_k)_{k \ge 0}$ with $w_{k+2} = P w_{k+1} - Q w_k$ for all $k$.
Then $\pi_U(n) = \rho_U(n)$ for every $n > 0$ coprime to $Q$; $mn$ has integral averages for all
$n > 0$ dividing $Q$ and all $m \in S'(U)$; and $S(U) = T(U)$. If $P$ is odd, then
$S'(U) = S(U)$, every $n \in S(U)$ and every $n > 0$ dividing $Q$ has integral averages, and if
moreover $P = 3$, then $P^2 - 4Q = 1$ and $S(U) = \{1\}$. If $P$ is even, then $S'(U)$ consists
of the odd elements of $S(U)$, every odd $n \in S(U)$ has integral averages, and if
$P = 2 + 2^k$ for some $k \ge 1$, then no $n > 1$ lies in $S'(U)$.

In the paper's notation $a = P$ and $b = -Q$, so the hypothesis is $b = -a + 1$, and the paper's
$E_U(n) = 1$ is $\pi_U(n) = \rho_U(n)$; the paper's conditions $a \ne 0, 1, 2$ follow from
nondegeneracy. The paper's condition on even $a$ is read as $a = 2 + 2^k$ (the exponent is set as
a superscript); the linear reading $a = 2 + 2k$ is false: for $a = 8$ ($b = -7$) one has
$\pi_U(3) = 3$ and $3 \mid U_1 + U_2 + U_3 = 1 + 8 + 57 = 66$, so $3 \in S'(U)$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.26
(`integers-2024-A36-thm-2-26`). -/
public theorem lucasAverageSet_of_p_eq_q_add_one (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = params.q + 1) :
    (∀ n : ℕ, 0 < n → IsCoprime (n : ℤ) params.q →
      lucasUPeriod params n = lucasURestrictedPeriod params n) ∧
    (∀ m n : ℕ, 0 < n → (n : ℤ) ∣ params.q → m ∈ lucasAverageSet params →
      lucasAllAveragesIntegral params (m * n)) ∧
    lucasPeriodSet params = lucasIndexDivisibleSet params ∧
    (Odd params.p →
      (∀ n, n ∈ lucasAverageSet params ↔ n ∈ lucasPeriodSet params) ∧
      (∀ n, n ∈ lucasPeriodSet params → lucasAllAveragesIntegral params n) ∧
      (params.p = 3 → params.p ^ 2 - 4 * params.q = 1 ∧ ∀ n, n ∈ lucasPeriodSet params ↔ n = 1) ∧
      ∀ n : ℕ, 0 < n → (n : ℤ) ∣ params.q → lucasAllAveragesIntegral params n) ∧
    (Even params.p →
      (∀ n, n ∈ lucasAverageSet params ↔ Odd n ∧ n ∈ lucasPeriodSet params) ∧
      (∀ k : ℕ, 1 ≤ k → params.p = 2 + 2 ^ k → ∀ n, 1 < n → n ∉ lucasAverageSet params) ∧
      ∀ n, Odd n → n ∈ lucasPeriodSet params → lucasAllAveragesIntegral params n) := by
  obtain ⟨hq1, hq2⟩ := q_ne_one_and_ne_neg_one_of_p_eq_q_add_one params hnd hp
  obtain ⟨-, hgeom, hstep, -, hperiod⟩ :=
    lucasUPeriod_eq_restricted_of_p_eq_q_add_one params hp hq1 hq2 hnd
  have hSdvd : ∀ n, n ∈ lucasPeriodSet params → (n : ℤ) ∣ lucasU params n := fun n hn =>
    ((lucasUPeriod_dvd_iff params n n).mp hn.2.2).1
  have hoddS : ∀ n, Odd n → n ∈ lucasPeriodSet params → n ∈ lucasAverageSet params :=
    fun n ho hn => ⟨hn, dvd_sum_Icc_of_odd_of_p_eq_q_add_one params hp hstep n ho (hSdvd n hn)⟩
  have hS'avg : ∀ n, n ∈ lucasAverageSet params → lucasAllAveragesIntegral params n :=
    fun n hn => (lcm_mem_lucasAverageSet params n n n hn hn dvd_rfl).2.2.1
  have h1S : 1 ∈ lucasPeriodSet params :=
    ⟨Nat.one_pos, by simpa using isCoprime_one_left,
      (lucasUPeriod_dvd_iff params 1 1).mpr ⟨by simp, by simp⟩⟩
  have h1S' : 1 ∈ lucasAverageSet params := ⟨h1S, by simp⟩
  have hdvdq : ∀ m n : ℕ, 0 < n → (n : ℤ) ∣ params.q → m ∈ lucasAverageSet params →
      lucasAllAveragesIntegral params (m * n) := by
    intro m n hn hnq hm
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · have hP : params.p ≡ 1 [ZMOD n] := by
        refine Int.modEq_iff_dvd.mpr ?_
        rw [show (1 : ℤ) - params.p = -params.q by rw [hp]; ring]
        exact dvd_neg.mpr hnq
      exact (lucasAllAveragesIntegral_of_dvd_q params m n h1 hm hnq (Or.inl hP)).2
    · obtain rfl : n = 1 := by omega
      rw [mul_one]
      exact hS'avg m hm
  refine ⟨hperiod, hdvdq, lucasPeriodSet_eq_lucasIndexDivisibleSet params hnd hp, ?_, ?_⟩
  · intro hodd
    have hqeven : Even params.q := by
      obtain ⟨c, hc⟩ := hodd
      exact ⟨c, by omega⟩
    have hSodd : ∀ n, n ∈ lucasPeriodSet params → Odd n := by
      intro n hn
      rcases Nat.even_or_odd n with he | ho
      · exfalso
        have h2n : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast he.two_dvd
        have hu := hn.2.1.isUnit_of_dvd' h2n hqeven.two_dvd
        rw [Int.isUnit_iff] at hu
        omega
      · exact ho
    refine ⟨fun n => ⟨fun h => h.1, fun h => hoddS n (hSodd n h) h⟩,
      fun n hn => hS'avg n (hoddS n (hSodd n hn) hn), ?_,
      fun n hn hnq => by simpa using hdvdq 1 n hn hnq h1S'⟩
    intro h3
    have hq : params.q = 2 := by omega
    refine ⟨by rw [h3, hq]; norm_num, fun n => ⟨fun hn => ?_, ?_⟩⟩
    · by_contra hne
      have hn1 : 1 < n := by have := hn.1; omega
      have h := minFac_dvd_q_sub_one_of_dvd_lucasU params hgeom n hn1 (hSdvd n hn)
      rw [hq, show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) by norm_num, Int.natCast_dvd_natCast,
        Nat.dvd_one] at h
      exact (Nat.minFac_prime (by omega)).one_lt.ne' h
    · rintro rfl
      exact h1S
  · intro heven
    have hSO : ∀ n, n ∈ lucasAverageSet params → Odd n := by
      intro n hn
      obtain ⟨c, hc⟩ := heven
      have h4 : params.p % 4 = 0 ∨ params.p % 4 = 2 := by omega
      rcases h4 with h4 | h4
      · exact (lucasU_sum_not_dvd_of_p_zero_mod_four params hnd
          (by change params.p % 4 = 0 % 4; omega)
          (by change -params.q % 4 = 1 % 4; omega)).2.2 n hn.1.1 hn.2
      · exact (lucasU_sum_not_dvd_of_p_two_mod_four params hnd
          (by change params.p % 4 = 2 % 4; omega)
          (by change -params.q % 4 = -1 % 4; omega)).2.2 n hn.1.1 hn.2
    refine ⟨fun n => ⟨fun h => ⟨hSO n h, h.1⟩, fun h => hoddS n h.1 h.2⟩, ?_,
      fun n ho hn => hS'avg n (hoddS n ho hn)⟩
    intro k hk hpk n hn1 hn
    have ho := hSO n hn
    have h := minFac_dvd_q_sub_one_of_dvd_lucasU params hgeom n hn1 (hSdvd n hn.1)
    rw [show params.q - 1 = ((2 ^ k : ℕ) : ℤ) by push_cast; omega, Int.natCast_dvd_natCast]
      at h
    have hℓ := Nat.minFac_prime (show n ≠ 1 by omega)
    have h2 : n.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
      (hℓ.dvd_of_dvd_pow h)
    have h2n : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h2n)

end MetaMathlibExt
