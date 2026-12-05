/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Lucas periods when $P = -Q - 1$

For $P = -Q - 1$, the signed difference $w_{j+1} + Qw_j$ of any solution of the
second-order recurrence alternates. For the Lucas sequence this identifies the multiplier
of a restricted return. For the nondegenerate pairs with $Q \ne 0, \pm1$ in Theorem 3.4,
it gives the period and restricted-period comparison at every positive modulus coprime to
$Q$. Modulus $1$ is excluded from the odd-period doubling clause.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, pp. 1–41,
  Theorem 3.4 and equation (3.2) (p. 34), https://math.colgate.edu/~integers/y36/y36.pdf.
* The signed closed-form induction adapts the proof of the closed form in
  `lucasUPeriod_eq_restricted_of_p_eq_q_add_one` from
  `MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage`.
-/

namespace MetaMathlibExt

/-- **Alternating difference for $P=-Q-1$.** If $w_{j+2}=(-Q-1)w_{j+1}-Qw_j$ over a
commutative ring, then $w_{j+1}+Qw_j=(-1)^j(w_1+Qw_0)$ for all $j\ge 0$. -/
public theorem secondOrder_add_q_mul_eq_neg_one_pow {R : Type*} [CommRing R] (q : R)
    (w : ℕ → R) (hw : ∀ j, w (j + 2) = (-q - 1) * w (j + 1) - q * w j) (j : ℕ) :
    w (j + 1) + q * w j = (-1) ^ j * (w 1 + q * w 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hw j, pow_succ]
    linear_combination -ih

/-- **Lucas sequences with $P = -Q - 1$.** Let $U$ be the Lucas sequence with integer parameters
$P$ and $Q$, where $P = -Q - 1$, $Q \neq \pm 1$ and the pair $(P, Q)$ is nondegenerate, and write
$\pi(n)$ and $\rho(n)$ for the period and the restricted period of $U$ modulo $n$. Then
$P^2 - 4Q = (Q - 1)^2$, and for every natural number $n$,
$(1 - Q) U_n = (-Q)^n - (-1)^n$ and $U_{n+1} = -Q U_n + (-1)^n$. Moreover, for every positive
integer $n$ with $\gcd(n, Q) = 1$: if $\rho(n)$ is even, then $\pi(n) = \rho(n)$ and
$U_{\rho(n)+1} \equiv 1 \pmod n$; if $n > 1$ and $\rho(n)$ is odd, then $\pi(n) = 2\rho(n)$ and
$U_{\rho(n)+1} \equiv -1 \pmod n$; and if $n > 1$, then $\pi(n)$ is even.

The hypothesis $n > 1$ in the odd case is needed: for $n = 1$ one has $\rho(1) = \pi(1) = 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 3.4
(`integers-2024-A36-thm-3-4`). -/
public theorem lucasUPeriod_of_p_eq_neg_q_sub_one
    (params : LucasSequenceParams) (hp : params.p = -params.q - 1) (hq1 : params.q ≠ 1)
    (hq2 : params.q ≠ -1) (hnd : IsNondegenerateLucasPair params.p params.q) :
    params.p ^ 2 - 4 * params.q = (params.q - 1) ^ 2 ∧
    (∀ n, (1 - params.q) * lucasU params n = (-params.q) ^ n - (-1) ^ n) ∧
    (∀ n, lucasU params (n + 1) = -params.q * lucasU params n + (-1) ^ n) ∧
    ∀ n : ℕ, 0 < n → IsCoprime (n : ℤ) params.q →
      (Even (lucasURestrictedPeriod params n) →
        lucasUPeriod params n = lucasURestrictedPeriod params n ∧
        lucasU params (lucasURestrictedPeriod params n + 1) ≡ 1 [ZMOD n]) ∧
      (1 < n → Odd (lucasURestrictedPeriod params n) →
        lucasUPeriod params n = 2 * lucasURestrictedPeriod params n ∧
        lucasU params (lucasURestrictedPeriod params n + 1) ≡ -1 [ZMOD n]) ∧
      (1 < n → Even (lucasUPeriod params n)) := by
  -- Retain the source hypotheses; the recurrence argument does not need nondegeneracy.
  have _ := And.intro hq1 (And.intro hq2 hnd)
  have hstep (j : ℕ) : lucasU params (j + 1) = -params.q * lucasU params j + (-1) ^ j := by
    have h := secondOrder_add_q_mul_eq_neg_one_pow params.q (lucasU params)
      (by simpa only [hp] using lucasU_add_two params) j
    simp only [lucasU_zero, lucasU_one, mul_zero, add_zero, mul_one] at h
    linear_combination h
  refine ⟨by rw [hp]; ring, ?_, hstep, ?_⟩
  · intro j
    induction j with
    | zero => simp only [lucasU_zero, mul_zero, pow_zero, sub_self]
    | succ j ih =>
      simp only [hstep, pow_succ]
      linear_combination -params.q * ih
  · intro m hm hcop
    let r := lucasURestrictedPeriod params m
    let t := lucasUPeriod params m
    obtain ⟨_, hrpos, hfull, hrestricted⟩ :=
      lucasUPeriod_isPeriod_of_secondOrder params m hm hcop _ (lucasU_add_two params)
    have hz : (m : ℤ) ∣ lucasU params r := by
      simpa only [r, Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd]
        using hrestricted 0
    have hsign {j : ℕ} (hj : (m : ℤ) ∣ lucasU params j) :
        lucasU params (j + 1) ≡ (-1) ^ j [ZMOD m] := by
      rw [hstep]
      simpa only [mul_zero, zero_add] using (hj.modEq_zero_int.mul_left (-params.q)).add_right _
    have hshift (j : ℕ) : lucasU params (j + r) ≡ (-1) ^ r * lucasU params j [ZMOD m] :=
      (hrestricted j).trans ((hsign hz).mul_right _)
    -- Zero residues are periodic with period r, since the multiplier is a unit.
    have hzeroPeriod : Function.Periodic (fun j => (m : ℤ) ∣ lucasU params j) r := by
      intro j
      exact propext ((hshift j).dvd_iff.trans ((isUnit_neg_one.pow r).dvd_mul_left))
    have htzero : (m : ℤ) ∣ lucasU params t := by
      simpa only [t, Nat.zero_add, lucasU_zero, Int.modEq_zero_iff_dvd] using hfull 0
    have hrt : r ∣ t := by
      by_contra hn
      have hdpos : 0 < t % r := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hn)
      have hd : (m : ℤ) ∣ lucasU params (t % r) := hzeroPeriod.map_mod_nat t ▸ htzero
      let s : ℤ := (-1) ^ (t % r)
      have hs : s * s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
      have hcong : s * lucasU params (t % r + 1) ≡ 1 [ZMOD m] := by
        have h := (hsign hd).mul_left s
        change _ ≡ s * s [ZMOD m] at h
        rwa [hs] at h
      obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hcong
      have hle : r ≤ t % r :=
        lucasURestrictedPeriod_le_of_return params m _ hdpos hd ⟨s, a, by linear_combination -ha⟩
      exact (not_le_of_gt (Nat.mod_lt _ hrpos)) hle
    have hteven (hm' : 1 < m) : Even t := by
      by_cases h2 : m = 2
      · subst m
        have hq : ¬ (2 : ℤ) ∣ params.q := fun hd => by
          have hu := hcop.isUnit_of_dvd hd
          norm_num [Int.isUnit_iff] at hu
        have ho : Odd params.q := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hq)
        have he : Even params.p := by rw [hp]; obtain ⟨a, ha⟩ := ho; exact ⟨-a - 1, by omega⟩
        have hg : ¬ 2 ∣ Int.gcd params.p params.q := fun hd =>
          hq (Int.dvd_gcd_iff.mp hd).2
        exact even_iff_two_dvd.mpr (((lucasU_mod_two params hg).2.2.1 he ho).1 t |>.mp htzero)
      · apply Nat.not_odd_iff_even.mp
        intro ho
        have halt (j : ℕ) : (-1 : ℤ) ^ (j + 2) =
            params.p * (-1) ^ (j + 1) - params.q * (-1) ^ j := by
          rw [hp, pow_succ _ (j + 1), pow_succ _ j]
          ring
        have h := (lucasUPeriod_isPeriod_of_secondOrder params m hm hcop _ halt).2.2.1 0
        have htwo : (m : ℤ) ∣ 2 := by
          simpa only [Nat.zero_add, pow_zero, ho.neg_one_pow, sub_neg_eq_add, one_add_one_eq_two, t]
            using Int.modEq_iff_dvd.mp h
        have := Int.natAbs_le_of_dvd_ne_zero htwo (by decide)
        simp at this
        omega
    have hreturn {j : ℕ} (hj : (m : ℤ) ∣ lucasU params j)
        (hone : lucasU params (j + 1) ≡ 1 [ZMOD m]) : t ∣ j :=
      (lucasUPeriod_dvd_iff params m j).mpr ⟨hj, by
        rw [← Int.dvd_neg, neg_sub]
        exact Int.modEq_iff_dvd.mp hone⟩
    refine ⟨?_, ?_, hteven⟩
    · intro he
      change Even r at he
      have hone : lucasU params (r + 1) ≡ 1 [ZMOD m] := by
        simpa only [he.neg_one_pow (α := ℤ)] using hsign hz
      exact ⟨Nat.dvd_antisymm (hreturn hz hone) hrt, hone⟩
    · intro hm' ho
      change Odd r at ho
      have hzero : (m : ℤ) ∣ lucasU params (2 * r) := by
        rw [two_mul, (hshift r).dvd_iff]
        exact dvd_mul_of_dvd_right hz _
      have hone : lucasU params (2 * r + 1) ≡ 1 [ZMOD m] := by
        have he : Even (2 * r) := even_iff_two_dvd.mpr (dvd_mul_right 2 r)
        simpa only [he.neg_one_pow (α := ℤ)] using hsign hzero
      exact ⟨Nat.dvd_antisymm (hreturn hzero hone)
        (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hteven hm')) hrt),
        by simpa only [ho.neg_one_pow (α := ℤ)] using hsign hz⟩

end MetaMathlibExt
