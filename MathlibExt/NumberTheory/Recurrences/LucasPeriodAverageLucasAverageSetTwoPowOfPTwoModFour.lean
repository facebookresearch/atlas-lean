/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Init
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Powers of two for Lucas sequences when `P ≡ 2` and `-Q ≡ 1` modulo `4`

This module proves `lucasAverageSet_two_pow_of_p_two_mod_four`: for a nondegenerate Lucas
pair with the stated congruences, every power `2 ^ i` with `i ≥ 1` lies in the period set,
Lucas sums gain
a factor of `2 ^ k` at exact 2-adic valuation `k ≥ 2`, the least even elements of the average
and period sets are `4` and `2`, and every `2 ^ k` with `k ≥ 2` is least in its divisibility
class with integral averages. The proof goes through the Lucas addition formula, 2-adic
lifting of shifted terms, and the error sequence `E n = U (n + 1) - Q * U n`.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.15
(`integers-2024-A36-thm-2-15`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Second term of the Lucas sequence.** For any parameters, $U_2 = P$. -/
private theorem lucasU_two (params : LucasSequenceParams) : lucasU params 2 = params.p := by
  have h := lucasU_add_two params 0
  simpa [lucasU_zero, lucasU_one] using h

/-- **Addition formula for the Lucas sequence.** For Lucas sequence parameters $(P, Q)$ and all
natural numbers $m$ and $n$, $U_{m+n+1} = U_{m+1} U_{n+1} - Q U_m U_n$. -/
private theorem lucasU_add (params : LucasSequenceParams) (m n : ℕ) :
    lucasU params (m + n + 1) =
      lucasU params (m + 1) * lucasU params (n + 1) -
        params.q * lucasU params m * lucasU params n := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one =>
    have h2 : (1 : ℕ) + 1 = 2 := rfl
    have h3 : 1 + n + 1 = n + 2 := by omega
    rw [h2, lucasU_two, lucasU_one, mul_one, h3]
    exact lucasU_add_two params n
  | more m ih0 ih1 =>
    have e1 := lucasU_add_two params (m + n + 1)
    have e2 := lucasU_add_two params (m + 1)
    have e3 := lucasU_add_two params m
    have i1 : m + 2 + n + 1 = (m + n + 1) + 2 := by omega
    have i2 : m + 1 + n + 1 = (m + n + 1) + 1 := by omega
    have i3 : m + 2 + 1 = (m + 1) + 2 := by omega
    have i4 : m + 1 + 1 = m + 2 := by omega
    rw [i1, i3]
    rw [i2, i4] at ih1
    rw [i4] at e2
    linear_combination e1 + params.p * ih1 - params.q * ih0 -
      lucasU params (n + 1) * e2 + params.q * lucasU params n * e3

/-- **The parameter $P$ is even.** From $P \equiv 2 \pmod 4$. -/
private theorem even_of_hp (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4]) :
    Even params.p := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hp
  exact ⟨1 - 2 * a, by omega⟩

/-- **The parameter $Q$ is odd.** From $-Q \equiv 1 \pmod 4$. -/
private theorem odd_of_hq (params : LucasSequenceParams) (hq : -params.q ≡ 1 [ZMOD 4]) :
    Odd params.q := by
  obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hq
  exact ⟨-1 + 2 * b, by omega⟩

/-- **The factor $P - Q - 1$ is twice an odd number.** From $P \equiv 2$ and $-Q \equiv 1
\pmod 4$, $P - Q - 1 \equiv 2 \pmod 4$. -/
private theorem odd_factor_of_hp_hq (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) : ∃ c : ℤ, Odd c ∧ params.p - params.q - 1 = 2 * c := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hp
  obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hq
  refine ⟨1 - 2 * (a + b), ⟨-(a + b), by ring⟩, by omega⟩

/-- **The parameter $Q$ is one modulo two.** From $Q$ odd. -/
private theorem zmod_two_eq_one_of_odd (params : LucasSequenceParams) (hQo : Odd params.q) :
    (params.q : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := hQo
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [hk]
  push_cast
  rw [h2, zero_mul, zero_add]

/-- **Parity of the Lucas sequence.** When $P$ is even and $Q$ is odd, $U_n \equiv n \pmod 2$
for every natural number $n$. -/
private theorem lucasU_zmod_two (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (n : ℕ) : ((lucasU params n : ℤ) : ZMod 2) = (n : ZMod 2) := by
  have hP2 : (params.p : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp hPe)
  have hQ2 := zmod_two_eq_one_of_odd params hQo
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU_zero]
  | one => simp [lucasU_one]
  | more n ih0 ih1 =>
    have e := lucasU_add_two params n
    have hcast : ((lucasU params (n + 2) : ℤ) : ZMod 2) =
        (params.p : ZMod 2) * ((lucasU params (n + 1) : ℤ) : ZMod 2) -
          (params.q : ZMod 2) * ((lucasU params n : ℤ) : ZMod 2) := by
      rw [e]
      push_cast
      ring
    have hR : ((n + 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast
      rw [h2, add_zero]
    rw [hcast, hP2, hQ2, ih0, ih1, zero_mul, one_mul, zero_sub, hR]
    exact ZMod.neg_eq_self_mod_two _

/-- **Even indices give even Lucas terms.** When $P$ is even and $Q$ is odd, $U_n$ is even for
even $n$. -/
private theorem lucasU_even_of_even (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (n : ℕ) (hn : Even n) : Even (lucasU params n) := by
  have hcast := lucasU_zmod_two params hPe hQo n
  have hn0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp hn)
  have h0 : ((lucasU params n : ℤ) : ZMod 2) = 0 := by rw [hcast, hn0]
  have hfin : ((2 : ℕ) : ℤ) ∣ lucasU params n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hfin2 : Even (lucasU params n) := even_iff_two_dvd.mpr (by simpa using hfin)
  exact hfin2

/-- **Odd indices give odd Lucas terms.** When $P$ is even and $Q$ is odd, $U_n$ is odd for
odd $n$. -/
private theorem lucasU_odd_of_odd (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (n : ℕ) (hn : Odd n) : Odd (lucasU params n) := by
  have hcast := lucasU_zmod_two params hPe hQo n
  have hn2 : (n : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hn
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [hk]
    push_cast
    rw [h2, zero_mul, zero_add]
  have h0 : (((lucasU params n - 1 : ℤ)) : ZMod 2) = 0 := by
    rw [Int.cast_sub, hcast, hn2]
    simp
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, by omega⟩

/-- **Powers of two are coprime to odd integers.** For odd $d$ and any $t$, $2^t$ is coprime
to $d$. -/
private theorem isCoprime_two_pow_of_odd (d : ℤ) (t : ℕ) (hodd : Odd d) :
    IsCoprime (((2 ^ t : ℕ)) : ℤ) d := by
  obtain ⟨c, hc⟩ := hodd
  have h2 : IsCoprime (2 : ℤ) d := ⟨-c, 1, by rw [hc]; ring⟩
  have h : IsCoprime ((2 : ℤ) ^ t) d := h2.pow_left
  simpa using h

/-- **Doubling at even indices.** For $s \ge 1$,
$U_{2s} = U_s U_{s+1} - Q U_{s-1} U_s$. -/
private theorem lucasU_two_mul (params : LucasSequenceParams) (s : ℕ) (hs : 1 ≤ s) :
    lucasU params (2 * s) = lucasU params s * lucasU params (s + 1) -
      params.q * lucasU params (s - 1) * lucasU params s := by
  have h := lucasU_add params (s - 1) s
  have h1 : s - 1 + s + 1 = 2 * s := by omega
  have h2 : s - 1 + 1 = s := by omega
  rwa [h1, h2] at h

/-- **Doubling at odd indices.** For every $m$, $U_{2m+1} = U_{m+1}^2 - Q U_m^2$. -/
private theorem lucasU_two_mul_succ (params : LucasSequenceParams) (m : ℕ) :
    lucasU params (2 * m + 1) = lucasU params (m + 1) * lucasU params (m + 1) -
      params.q * lucasU params m * lucasU params m := by
  have h := lucasU_add params m m
  have h1 : m + m + 1 = 2 * m + 1 := by omega
  rwa [h1] at h

/-- **The doubling cofactor is even.** When $P$ is even and $Q$ is odd, for $s \ge 1$ the factor
$U_{s+1} - Q U_{s-1}$ in $U_{2s} = U_s (U_{s+1} - Q U_{s-1})$ is even. -/
private theorem even_doubling_cofactor (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (s : ℕ) (hs : 1 ≤ s) :
    (2 : ℤ) ∣ lucasU params (s + 1) - params.q * lucasU params (s - 1) := by
  have hQ2 := zmod_two_eq_one_of_odd params hQo
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hSp : ((s + 1 : ℕ) : ZMod 2) = (s : ZMod 2) + 1 := by push_cast; ring
  have hSm : ((s - 1 : ℕ) : ZMod 2) = (s : ZMod 2) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; ring
  have h0 : (((lucasU params (s + 1) - params.q * lucasU params (s - 1) : ℤ)) : ZMod 2) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, lucasU_zmod_two params hPe hQo (s + 1),
      lucasU_zmod_two params hPe hQo (s - 1), hQ2, hSp, hSm]
    linear_combination h2
  have hd : ((2 : ℕ) : ℤ) ∣ lucasU params (s + 1) - params.q * lucasU params (s - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  simpa using hd

/-- **Two-adic divisibility of Lucas terms.** When $P$ is even and $Q$ is odd, $2^t \mid U_n$
whenever $2^t \mid n$. -/
private theorem lucasU_dvd_of_two_pow_dvd (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (t s : ℕ) : ((2 ^ t : ℕ) : ℤ) ∣ lucasU params (2 ^ t * s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hS : 2 ^ (t + 1) * s = 2 * (2 ^ t * s) := by ring
    rw [hS]
    by_cases hS0 : 2 ^ t * s = 0
    · rw [hS0]
      simp only [mul_zero, lucasU_zero]
      exact dvd_zero _
    · have hS1 : 1 ≤ 2 ^ t * s := Nat.one_le_iff_ne_zero.mpr hS0
      have h2mul := lucasU_two_mul params (2 ^ t * s) hS1
      rw [h2mul]
      have hfactor : lucasU params (2 ^ t * s) * lucasU params (2 ^ t * s + 1) -
          params.q * lucasU params (2 ^ t * s - 1) * lucasU params (2 ^ t * s) =
          lucasU params (2 ^ t * s) *
            (lucasU params (2 ^ t * s + 1) - params.q * lucasU params (2 ^ t * s - 1)) := by
        ring
      rw [hfactor, pow_succ]
      have hC := even_doubling_cofactor params hPe hQo (2 ^ t * s) hS1
      have hgoal : ((2 ^ t * 2 : ℕ) : ℤ) ∣ lucasU params (2 ^ t * s) *
          (lucasU params (2 ^ t * s + 1) - params.q * lucasU params (2 ^ t * s - 1)) := by
        have hmul := mul_dvd_mul ih hC
        push_cast at hmul ⊢
        exact hmul
      exact hgoal

/-- **Odd-index Lucas terms are one modulo four.** When $P$ is even, $Q$ is odd and
$-Q \equiv 1 \pmod 4$, $U_{2t+1} \equiv 1 \pmod 4$ for every $t$. -/
private theorem lucasU_two_mul_succ_mod_four (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (hq : -params.q ≡ 1 [ZMOD 4]) (t : ℕ) :
    (4 : ℤ) ∣ lucasU params (2 * t + 1) - 1 := by
  have hadd := lucasU_two_mul_succ params t
  rw [hadd]
  rcases Nat.even_or_odd t with ht | ht
  · have ht1 : Odd (t + 1) := by obtain ⟨k, hk⟩ := ht; exact ⟨k, by omega⟩
    obtain ⟨a, ha⟩ := lucasU_even_of_even params hPe hQo t ht
    obtain ⟨b, hb⟩ := lucasU_odd_of_odd params hPe hQo (t + 1) ht1
    refine ⟨b * b + b - params.q * a * a, by rw [ha, hb]; ring⟩
  · have ht1 : Even (t + 1) := by obtain ⟨k, hk⟩ := ht; exact ⟨k + 1, by omega⟩
    obtain ⟨a, ha⟩ := lucasU_even_of_even params hPe hQo (t + 1) ht1
    obtain ⟨b, hb⟩ := lucasU_odd_of_odd params hPe hQo t ht
    obtain ⟨c0, hc0⟩ := Int.modEq_iff_dvd.mp hq
    have hc0' : params.q = 4 * c0 - 1 := by omega
    refine ⟨a * a - params.q * (b * b + b) - c0, by rw [ha, hb, hc0']; ring⟩

/-- **Lifting step for shifted Lucas terms.** When $P$ is even and $Q$ is odd, if
$2^j \mid U_{2^j+1} - 1$ with $j \ge 1$, then $2^{j+1} \mid U_{2^{j+1}+1} - 1$. -/
private theorem lucasU_succ_step (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (j : ℕ) (hj : 1 ≤ j)
    (ih : ((2 ^ j : ℕ) : ℤ) ∣ lucasU params (2 ^ j + 1) - 1) :
    ((2 ^ (j + 1) : ℕ) : ℤ) ∣ lucasU params (2 ^ (j + 1) + 1) - 1 := by
  have h1 : 2 ^ (j + 1) + 1 = 2 * (2 ^ j) + 1 := by rw [pow_succ']
  have hadd := lucasU_two_mul_succ params (2 ^ j)
  rw [h1, hadd]
  obtain ⟨t, ht⟩ := ih
  have hs0 := lucasU_dvd_of_two_pow_dvd params hPe hQo j 1
  simp only [mul_one] at hs0
  obtain ⟨s, hs⟩ := hs0
  have hi1 : j = (j - 1) + 1 := by omega
  have hA : ((2 ^ j : ℕ) : ℤ) = 2 * ((2 ^ (j - 1) : ℕ) : ℤ) := by
    rw [hi1, pow_succ']; norm_cast
  have h2p : ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * ((2 ^ j : ℕ) : ℤ) := by
    rw [pow_succ']; norm_cast
  refine ⟨t + ((2 ^ (j - 1) : ℕ) : ℤ) * (t * t - params.q * s * s), ?_⟩
  linear_combination (lucasU params (2 ^ j + 1) + 1 + ((2 ^ j : ℕ) : ℤ) * t) * ht -
    params.q * (lucasU params (2 ^ j) + ((2 ^ j : ℕ) : ℤ) * s) * hs +
    ((2 ^ j : ℕ) : ℤ) * (t * t - params.q * s * s) * hA -
    (t + ((2 ^ (j - 1) : ℕ) : ℤ) * (t * t - params.q * s * s)) * h2p

/-- **Shifted Lucas terms at powers of two.** When $P$ is even and $Q$ is odd,
$2^i \mid U_{2^i+1} - 1$ for every $i$. -/
private theorem lucasU_succ_dvd (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (i : ℕ) : ((2 ^ i : ℕ) : ℤ) ∣ lucasU params (2 ^ i + 1) - 1 := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hU3odd := lucasU_odd_of_odd params hPe hQo 3 ⟨1, by norm_num⟩
    obtain ⟨b, hb⟩ := hU3odd
    have g1 : (2 : ℕ) ^ 1 = 2 := pow_one _
    have g2 : (2 : ℕ) ^ 1 + 1 = 3 := by rw [pow_one]
    rw [g2, g1, hb]
    refine ⟨b, by push_cast; ring⟩
  | more i ih0 ih1 =>
    have hstep := lucasU_succ_step params hPe hQo (i + 1) (by omega) ih1
    have e : i + 1 + 1 = i + 2 := by omega
    rwa [e] at hstep

/-- **Powers of two lie in the period set.** When $P \equiv 2$ and $-Q \equiv 1 \pmod 4$,
$2^i$ is positive, coprime to $Q$, and a multiple of its Lucas period, for every $i$. -/
private theorem period_mem (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) (i : ℕ) : 2 ^ i ∈ lucasPeriodSet params := by
  have hPe := even_of_hp params hp
  have hQo := odd_of_hq params hq
  refine ⟨pow_pos (by norm_num) i, isCoprime_two_pow_of_odd params.q i hQo, ?_⟩
  have hU0 := lucasU_dvd_of_two_pow_dvd params hPe hQo i 1
  simp only [mul_one] at hU0
  have hU1 := lucasU_succ_dvd params hPe hQo i
  exact (lucasUPeriod_dvd_iff params (2 ^ i) (2 ^ i)).mpr ⟨hU0, hU1⟩

/-- **Addition formula for the error sequence.** For $E_n = U_{n+1} - Q U_n$ and $a \ge 1$,
$E_{a+b} = U_{b+1} E_a - Q U_b E_{a-1}$. -/
private theorem lucasE_add (params : LucasSequenceParams) (a b : ℕ) (ha : 1 ≤ a) :
    lucasU params (a + b + 1) - params.q * lucasU params (a + b) =
      lucasU params (b + 1) * (lucasU params (a + 1) - params.q * lucasU params a) -
        params.q * lucasU params b * (lucasU params a - params.q * lucasU params (a - 1)) := by
  have h1 := lucasU_add params a b
  have h2 := lucasU_add params (a - 1) b
  have e1 : a - 1 + b + 1 = a + b := by omega
  have e2 : a - 1 + 1 = a := by omega
  rw [e1, e2] at h2
  linear_combination h1 - params.q * h2

/-- **Doubling formula for the error sequence.** For $E_n = U_{n+1} - Q U_n$ and $m \ge 1$,
$E_{2m} - 1 = (U_{m+1} + 1)(E_m - 1) - Q U_m (E_{m-1} - 1)$. -/
private theorem lucasE_double (params : LucasSequenceParams) (m : ℕ) (hm : 1 ≤ m) :
    (lucasU params (2 * m + 1) - params.q * lucasU params (2 * m)) - 1 =
      (lucasU params (m + 1) + 1) *
        ((lucasU params (m + 1) - params.q * lucasU params m) - 1) -
        params.q * lucasU params m *
          ((lucasU params m - params.q * lucasU params (m - 1)) - 1) := by
  have h := lucasE_add params m m hm
  have e1 : m + m + 1 = 2 * m + 1 := by omega
  have e2 : m + m = 2 * m := by omega
  rw [e1, e2] at h
  linear_combination h

/-- **The error sequence is odd at odd indices.** For $E_n = U_{n+1} - Q U_n$ with $P$ even and
$Q$ odd, $E_t - 1$ is even for odd $t$. -/
private theorem even_E_sub_one_of_odd (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (t : ℕ) (ht : Odd t) :
    (2 : ℤ) ∣ (lucasU params (t + 1) - params.q * lucasU params t) - 1 := by
  have ht1 : Even (t + 1) := by obtain ⟨k, hk⟩ := ht; exact ⟨k + 1, by omega⟩
  obtain ⟨a, ha⟩ := lucasU_even_of_even params hPe hQo (t + 1) ht1
  obtain ⟨b, hb⟩ := lucasU_odd_of_odd params hPe hQo t ht
  obtain ⟨c, hc⟩ := hQo
  refine ⟨a - 2 * b * c - c - b - 1, by rw [ha, hb, hc]; ring⟩

/-- **The error sequence is one modulo four below powers of two.** For $E_n = U_{n+1} - Q U_n$
with $P$ even, $Q$ odd and $-Q \equiv 1 \pmod 4$, $E_{2^j-1} \equiv 1 \pmod 4$ for $j \ge 2$. -/
private theorem lucasE_mod_four (params : LucasSequenceParams) (hPe : Even params.p)
    (hQo : Odd params.q) (hq : -params.q ≡ 1 [ZMOD 4]) (j : ℕ) (hj : 2 ≤ j) :
    (4 : ℤ) ∣ (lucasU params (2 ^ j) - params.q * lucasU params (2 ^ j - 1)) - 1 := by
  have hj2 : j = 2 + (j - 2) := by omega
  have h4dvd : ((4 : ℕ) : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [hj2, pow_add, h4, Nat.cast_mul]
    exact dvd_mul_right _ _
  have hw := lucasU_dvd_of_two_pow_dvd params hPe hQo j 1
  simp only [mul_one] at hw
  have h1 : (4 : ℤ) ∣ lucasU params (2 ^ j) := by
    obtain ⟨u, hu⟩ := h4dvd.trans hw
    exact ⟨u, by omega⟩
  have hodd : Odd (2 ^ j - 1) := by
    have h2j : (2 : ℕ) ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ', show (j - 1) + 1 = j by omega]
    have hpos : 0 < (2 : ℕ) ^ (j - 1) := pow_pos (by norm_num) _
    exact ⟨2 ^ (j - 1) - 1, by omega⟩
  obtain ⟨t, ht⟩ := hodd
  have h2 := lucasU_two_mul_succ_mod_four params hPe hQo hq t
  rw [← ht] at h2
  have h3 : (4 : ℤ) ∣ params.q + 1 := by
    obtain ⟨c0, hc0⟩ := Int.modEq_iff_dvd.mp hq
    exact ⟨c0, by omega⟩
  have heq : (lucasU params (2 ^ j) - params.q * lucasU params (2 ^ j - 1)) - 1 =
      lucasU params (2 ^ j) - params.q * (lucasU params (2 ^ j - 1) - 1) - (params.q + 1) := by
    ring
  rw [heq]
  exact dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_right h2 _)) h3

/-- **The error sequence at pure powers of two.** For $E_n = U_{n+1} - Q U_n$ with
$P \equiv 2$ and $-Q \equiv 1 \pmod 4$, $2^{j+1} \mid E_{2^j} - 1$ for $j \ge 2$. -/
private theorem lucasE_pure (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) (j : ℕ) (hj : 2 ≤ j) :
    ((2 ^ (j + 1) : ℕ) : ℤ) ∣
      (lucasU params (2 ^ j + 1) - params.q * lucasU params (2 ^ j)) - 1 := by
  have hPe := even_of_hp params hp
  have hQo := odd_of_hq params hq
  induction j, hj using Nat.le_induction with
  | base =>
    have g1 : (2 : ℕ) ^ (2 + 1) = 8 := by norm_num
    have g3 : (2 : ℕ) ^ (2 : ℕ) + 1 = 5 := by norm_num
    have g2 : (2 : ℕ) ^ (2 : ℕ) = 4 := by norm_num
    rw [g1, g3, g2]
    have hU3 : lucasU params 3 = params.p * params.p - params.q := by
      have e : lucasU params 3 = params.p * lucasU params 2 - params.q * lucasU params 1 :=
        lucasU_add_two params 1
      rw [lucasU_two, lucasU_one, mul_one] at e
      exact e
    have hU4 : lucasU params 4 =
        params.p * (params.p * params.p - params.q) - params.q * params.p := by
      have e : lucasU params 4 = params.p * lucasU params 3 - params.q * lucasU params 2 :=
        lucasU_add_two params 2
      rw [hU3, lucasU_two] at e
      exact e
    have hU5 : lucasU params 5 =
        params.p * (params.p * (params.p * params.p - params.q) - params.q * params.p) -
          params.q * (params.p * params.p - params.q) := by
      have e : lucasU params 5 = params.p * lucasU params 4 - params.q * lucasU params 3 :=
        lucasU_add_two params 3
      rw [hU4, hU3] at e
      exact e
    have hE4 : (lucasU params 5 - params.q * lucasU params 4) - 1 =
        params.p ^ 4 - params.q * params.p ^ 3 - 3 * params.p ^ 2 * params.q +
          2 * params.p * params.q ^ 2 + params.q ^ 2 - 1 := by
      rw [hU5, hU4]; ring
    rw [hE4]
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hp
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hq
    have hP : params.p = 2 - 4 * a := by omega
    have hQ : params.q = -1 + 4 * b := by omega
    rw [hP, hQ]
    refine ⟨5 - 29 * a + 56 * a * b - 16 * a * b ^ 2 + 66 * a ^ 2 - 72 * a ^ 2 * b -
      72 * a ^ 3 + 32 * a ^ 3 * b + 32 * a ^ 4 - 15 * b + 10 * b ^ 2, by push_cast; ring⟩
  | succ j hj ih =>
    have e2 : (2 : ℕ) ^ (j + 1) = 2 * (2 ^ j) := pow_succ' _ _
    rw [e2]
    have h1j : 1 ≤ (2 : ℕ) ^ j := by
      have h := pow_pos (show (0 : ℕ) < 2 by norm_num) j; omega
    rw [lucasE_double params (2 ^ j) h1j]
    have eT1 : ((2 ^ (j + 1 + 1) : ℕ) : ℤ) = 2 * ((2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [pow_succ']; norm_cast
    rw [eT1]
    have hodd2 : Odd (2 ^ j + 1) := by
      have h2j : (2 : ℕ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ', show (j - 1) + 1 = j by omega]
      exact ⟨2 ^ (j - 1), by omega⟩
    have hUodd := lucasU_odd_of_odd params hPe hQo (2 ^ j + 1) hodd2
    obtain ⟨b, hb⟩ := hUodd
    have h2dvd : (2 : ℤ) ∣ lucasU params (2 ^ j + 1) + 1 := ⟨b + 1, by omega⟩
    have hT1 : 2 * ((2 ^ (j + 1) : ℕ) : ℤ) ∣ (lucasU params (2 ^ j + 1) + 1) *
        (((lucasU params (2 ^ j + 1) - params.q * lucasU params (2 ^ j)) - 1)) :=
      mul_dvd_mul h2dvd ih
    have hwU := lucasU_dvd_of_two_pow_dvd params hPe hQo j 1
    simp only [mul_one] at hwU
    have hF := lucasE_mod_four params hPe hQo hq j hj
    have eN : (2 : ℕ) ^ j * 4 = 2 * 2 ^ (j + 1) := by rw [pow_succ']; ring
    have e59 : ((2 ^ j : ℕ) : ℤ) * 4 = 2 * ((2 ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast eN
    have hUF : 2 * ((2 ^ (j + 1) : ℕ) : ℤ) ∣ lucasU params (2 ^ j) *
        (((lucasU params (2 ^ j) - params.q * lucasU params (2 ^ j - 1)) - 1)) := by
      have hmul := mul_dvd_mul hwU hF
      rw [e59] at hmul
      exact hmul
    have hT2 : 2 * ((2 ^ (j + 1) : ℕ) : ℤ) ∣ params.q * lucasU params (2 ^ j) *
        (((lucasU params (2 ^ j) - params.q * lucasU params (2 ^ j - 1)) - 1)) := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hUF _
    exact dvd_sub hT1 hT2

/-- **The error sequence at multiples of powers of two.** For $E_n = U_{n+1} - Q U_n$ with
$P \equiv 2$ and $-Q \equiv 1 \pmod 4$, $2^{j+1} \mid E_{2^j m} - 1$ for $j \ge 2$ and all $m$. -/
private theorem lucasE_strong (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) (j m : ℕ) (hj : 2 ≤ j) :
    ((2 ^ (j + 1) : ℕ) : ℤ) ∣
      (lucasU params (2 ^ j * m + 1) - params.q * lucasU params (2 ^ j * m)) - 1 := by
  have hPe := even_of_hp params hp
  have hQo := odd_of_hq params hq
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, lucasU_zero, lucasU_one, sub_zero, sub_self]
    exact dvd_zero _
  | succ m ih =>
    have hdecomp : 2 ^ j * (m + 1) = 2 ^ j + 2 ^ j * m := by ring
    rw [hdecomp]
    have h1j : 1 ≤ (2 : ℕ) ^ j := by
      have h := pow_pos (show (0 : ℕ) < 2 by norm_num) j; omega
    have hadd := lucasE_add params (2 ^ j) (2 ^ j * m) h1j
    have hsplit : (lucasU params (2 ^ j + 2 ^ j * m + 1) -
        params.q * lucasU params (2 ^ j + 2 ^ j * m)) - 1 =
        lucasU params (2 ^ j * m + 1) *
          ((lucasU params (2 ^ j + 1) - params.q * lucasU params (2 ^ j)) - 1) -
          params.q * lucasU params (2 ^ j * m) *
            ((lucasU params (2 ^ j) - params.q * lucasU params (2 ^ j - 1)) - 1) +
          (((lucasU params (2 ^ j * m + 1) - params.q * lucasU params (2 ^ j * m)) - 1)) := by
      linear_combination hadd
    rw [hsplit]
    have hA := lucasE_pure params hp hq j hj
    have hB := lucasU_dvd_of_two_pow_dvd params hPe hQo j m
    have hCodd : Odd (2 ^ j - 1) := by
      have h2j : (2 : ℕ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ', show (j - 1) + 1 = j by omega]
      have hpos : 0 < (2 : ℕ) ^ (j - 1) := pow_pos (by norm_num) _
      exact ⟨2 ^ (j - 1) - 1, by omega⟩
    have hC := even_E_sub_one_of_odd params hPe hQo (2 ^ j - 1) hCodd
    rw [Nat.sub_add_cancel h1j] at hC
    have hT1 : ((2 ^ (j + 1) : ℕ) : ℤ) ∣ lucasU params (2 ^ j * m + 1) *
        (((lucasU params (2 ^ j + 1) - params.q * lucasU params (2 ^ j)) - 1)) :=
      dvd_mul_of_dvd_right hA _
    have e2j : ((2 ^ j : ℕ) : ℤ) * 2 = ((2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    have hT2 : ((2 ^ (j + 1) : ℕ) : ℤ) ∣ params.q * lucasU params (2 ^ j * m) *
        (((lucasU params (2 ^ j) - params.q * lucasU params (2 ^ j - 1)) - 1)) := by
      have hmul := mul_dvd_mul hB hC
      rw [e2j] at hmul
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hmul _
    exact dvd_add (dvd_sub hT1 hT2) ih

/-- **Two-adic divisibility of Lucas sums.** When $P \equiv 2$ and $-Q \equiv 1 \pmod 4$,
$2^k \mid U_1 + \dots + U_n$ for $k \ge 2$ and $2^k \mid n$. -/
private theorem sum_dvd (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) (n k : ℕ) (hk : 2 ≤ k) (hdiv : 2 ^ k ∣ n) :
    ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
  obtain ⟨m, rfl⟩ := hdiv
  obtain ⟨c, hcodd, hc⟩ := odd_factor_of_hp_hq params hp hq
  have hne : params.p - params.q - 1 ≠ 0 := by
    obtain ⟨t, ht⟩ := hcodd
    omega
  have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hp
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hq
    have hP : params.p = 2 - 4 * a := by omega
    have hQ : params.q = 4 * b - 1 := by omega
    have hexpand : params.p ^ 2 - 4 * params.q = 8 + 16 * (a ^ 2 - a - b) := by
      rw [hP, hQ]; ring
    omega
  have hsum :=
    ((secondOrder_sum_formula params hD (lucasU params) (lucasU_add_two params)).1 hne).1
      (2 ^ k * m)
  rw [lucasU_zero, lucasU_one] at hsum
  have hE := lucasE_strong params hp hq k m hk
  have hconn : (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 (2 ^ k * m), lucasU params i =
      (lucasU params (2 ^ k * m + 1) - params.q * lucasU params (2 ^ k * m)) - 1 := by
    linear_combination hsum
  rw [hc] at hconn
  rw [← hconn] at hE
  have h2k1 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
    rw [pow_succ']; norm_cast
  rw [h2k1] at hE
  have hassoc : 2 * c * ∑ i ∈ Finset.Icc 1 (2 ^ k * m), lucasU params i =
      2 * (c * ∑ i ∈ Finset.Icc 1 (2 ^ k * m), lucasU params i) := by ring
  rw [hassoc] at hE
  have hcancel : ((2 ^ k : ℕ) : ℤ) ∣
      c * ∑ i ∈ Finset.Icc 1 (2 ^ k * m), lucasU params i :=
    (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hE
  have hcop := isCoprime_two_pow_of_odd c k hcodd
  exact hcop.dvd_of_dvd_mul_left hcancel

/-- **Two is not in the average set.** Since $U_1 + U_2 = 1 + P$ is odd when $P$ is even,
$2 \nmid U_1 + U_2$. -/
private theorem two_not_mem_avg (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4]) :
    2 ∉ lucasAverageSet params := by
  intro h2mem
  obtain ⟨hper2, hsum2⟩ := h2mem
  have hS2 : ∑ i ∈ Finset.Icc 1 2, lucasU params i = 1 + params.p := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_insert h12, Finset.sum_singleton, lucasU_one, lucasU_two]
  rw [hS2] at hsum2
  obtain ⟨a, ha⟩ := even_of_hp params hp
  obtain ⟨t, ht⟩ := hsum2
  omega

/-- **Four is the least even element of the average set.** $4 = 2^2$ lies in $S'(U)$; $0$ is
excluded because elements of $S'(U)$ are positive, and $2$ is excluded by `two_not_mem_avg`. -/
private theorem least_even_avg (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) : IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet params} 4 := by
  constructor
  · have e22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have hper := period_mem params hp hq 2
    have hsum := sum_dvd params hp hq (2 ^ 2) 2 le_rfl dvd_rfl
    refine ⟨by decide, ?_⟩
    rw [← e22]
    exact ⟨hper, hsum⟩
  · intro x hx
    obtain ⟨heven, havg⟩ := hx
    have hne : x ≠ 2 := fun h => two_not_mem_avg params hp (h ▸ havg)
    obtain ⟨⟨hpos, -, -⟩, -⟩ := havg
    omega

/-- **Two is the least even element of the period set.** $2 = 2^1$ lies in $S(U)$, and every
positive even number is at least $2$. -/
private theorem least_even_per (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) : IsLeast {x | 2 ∣ x ∧ x ∈ lucasPeriodSet params} 2 := by
  constructor
  · have h := period_mem params hp hq 1
    have e : (2 : ℕ) ^ 1 = 2 := pow_one _
    refine ⟨dvd_rfl, ?_⟩
    rwa [e] at h
  · intro x hx
    obtain ⟨heven, hper⟩ := hx
    obtain ⟨hpos, -, -⟩ := hper
    omega

/-- **Powers of two are least in their residue classes.** For $k \ge 2$, $2^k$ is the least
multiple of $2^k$ in $S'(U)$ and in $S(U)$, and it has integral averages. -/
private theorem least_pow_avg_and_per (params : LucasSequenceParams) (hp : params.p ≡ 2 [ZMOD 4])
    (hq : -params.q ≡ 1 [ZMOD 4]) (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ k) ∧
      IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k) ∧
      lucasAllAveragesIntegral params (2 ^ k) := by
  have hmem_avg : (2 ^ k) ∈ lucasAverageSet params :=
    ⟨period_mem params hp hq k, sum_dvd params hp hq (2 ^ k) k hk dvd_rfl⟩
  have hmem_per : (2 ^ k) ∈ lucasPeriodSet params := period_mem params hp hq k
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  refine ⟨⟨⟨dvd_rfl, hmem_avg⟩, fun x hx => ?_⟩, ⟨⟨dvd_rfl, hmem_per⟩, fun x hx => ?_⟩,
    (lcm_mem_lucasAverageSet params (2 ^ k) (2 ^ k) (2 ^ k) hmem_avg hmem_avg
      dvd_rfl).2.2.1⟩
  · obtain ⟨hdiv, havg⟩ := hx
    obtain ⟨⟨hposx, -, -⟩, -⟩ := havg
    exact Nat.le_of_dvd hposx hdiv
  · obtain ⟨hdiv, hper⟩ := hx
    obtain ⟨hposx, -, -⟩ := hper
    exact Nat.le_of_dvd hposx hdiv
/-- **Powers of two when $P \equiv 2$ and $-Q \equiv 1 \pmod 4$.** Let $P$ and $Q \ne 0$ be
integers forming a nondegenerate Lucas pair with $P \equiv 2 \pmod 4$ and $-Q \equiv 1 \pmod 4$,
and let $U$ be the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and
$U_{k+2} = P U_{k+1} - Q U_k$. Let $S(U)$ be the set of positive integers $n$ coprime to $Q$ such
that the period $\pi_U(n)$ of $U$ modulo $n$ divides $n$, let $S'(U)$ be the set of $n \in S(U)$
with $n \mid U_1 + \dots + U_n$, and say that a natural number $x$ has integral averages if
$x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Then $2^i \in S(U)$ for every $i \ge 1$; for every
$k \ge 2$ and every natural number $n$ with $2^k \mid n$ and $2^{k+1} \nmid n$, one has
$2^k \mid U_1 + \dots + U_n$; the least even element of $S'(U)$ is $4$, while the least even
element of $S(U)$ is $2$; and for every $k \ge 2$, $2^k$ is the least multiple of $2^k$ in
$S'(U)$ and in $S(U)$, and $2^k$ has integral averages.

In the paper's notation $a = P$ and $b = -Q$, so the hypotheses are $a \equiv 2$ and
$b \equiv 1 \pmod 4$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.15
(`integers-2024-A36-thm-2-15`). -/
public theorem lucasAverageSet_two_pow_of_p_two_mod_four (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p ≡ 2 [ZMOD 4]) (hq : -params.q
        ≡ 1 [ZMOD 4]) :
    (∀ i, 1 ≤ i → 2 ^ i ∈ lucasPeriodSet params) ∧
    (∀ n k : ℕ, 2 ≤ k → 2 ^ k ∣ n → ¬ 2 ^ (k + 1) ∣ n →
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) ∧
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet params} 4 ∧
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasPeriodSet params} 2 ∧
    ∀ k, 2 ≤ k → IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ k) ∧
      IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k) ∧
      lucasAllAveragesIntegral params (2 ^ k)
    := by
  -- The conclusion follows from the mod-4 hypotheses alone; `hnd` is retained for the interface.
  have _ := hnd
  have hA : ∀ i, 1 ≤ i → 2 ^ i ∈ lucasPeriodSet params :=
    fun i _ => period_mem params hp hq i
  have hB : ∀ n k : ℕ, 2 ≤ k → 2 ^ k ∣ n → ¬ 2 ^ (k + 1) ∣ n →
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i :=
    fun n k hk hdiv _ => sum_dvd params hp hq n k hk hdiv
  have hC := least_even_avg params hp hq
  have hD := least_even_per params hp hq
  have hE : ∀ k, 2 ≤ k → IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ k) ∧
      IsLeast {x | 2 ^ k ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k) ∧
      lucasAllAveragesIntegral params (2 ^ k) :=
    fun k hk => least_pow_avg_and_per params hp hq k hk
  exact ⟨hA, hB, hC, hD, hE⟩

end

end MetaMathlibExt
