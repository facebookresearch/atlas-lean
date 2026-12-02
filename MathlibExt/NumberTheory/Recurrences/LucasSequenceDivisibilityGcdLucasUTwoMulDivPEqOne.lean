/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantGcd
public import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceFirstKind
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo

/-! # Coprimality of `U_{2n} / P` and `P`

For coprime integer parameters $P,Q$ with $P,Q \ne 0$, the quotient $U_{2n}/P$ is
coprime to $P$ when $n > 0$ and $\gcd(n,P)=1$.

For the same parameters, write $D=P^2-4Q$. If $m$ is odd, $\gcd(m,PQD)=1$, and
$3\nmid m$ when both parameters are odd, then $U_m$ and $U_{2m}/P$ are odd and
coprime to $D$. The proof also covers $D=0$, where the coprimality hypothesis
on $m$ forces $m=1$.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, pp. 1–32, Lemma 2.6 (p. 5, "in particular" claim)
  and Lemma 4.10 (pp. 13–14), https://math.colgate.edu/~integers/z107/z107.pdf.
  Lemma 4.10 uses Proposition 2.3 (v) and Lemmas 2.6, 2.7 and 4.9.
* At odd primes dividing $D$, the proof uses `lucas_binet_formulas_of_field` from
  `MathlibExt.NumberTheory.Recurrences.LucasBinetFormula` instead of the binomial expansion.
-/

namespace MetaMathlibExt

/-- **Recurrence for the even subsequence.** For Lucas sequence parameters `(P, Q)` and every
natural number `a`, `U_{a+4} = (P ^ 2 - 2 * Q) * U_{a+2} - Q ^ 2 * U_a`. -/
private theorem lucasU_even_add_four (L : LucasSequenceParams) (a : ℕ) :
    lucasU L (a + 4) = (L.p ^ 2 - 2 * L.q) * lucasU L (a + 2) - L.q ^ 2 * lucasU L a := by
  have r1 := lucasU_add_two L (a + 2)
  have r2 := lucasU_add_two L (a + 1)
  have r3 := lucasU_add_two L a
  rw [show a + 2 + 2 = a + 4 by omega, show a + 2 + 1 = a + 3 by omega] at r1
  rw [show a + 1 + 2 = a + 3 by omega, show a + 1 + 1 = a + 2 by omega] at r2
  linear_combination r1 + L.p * r2 + L.q * r3

/-- **The quotient `U_{2m+2} / P` modulo `P`.** For Lucas sequence parameters `(P, Q)` and every
natural number `m`, `P ^ 2` divides `U_{2 * m + 2} - P * ((-1) ^ m * (m + 1) * Q ^ m)`. -/
private theorem lucasU_two_mul_sub (L : LucasSequenceParams) (m : ℕ) :
    L.p ^ 2 ∣ lucasU L (2 * m + 2) -
      L.p * ((-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) * L.q ^ m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [show 2 * 0 + 2 = 2 by omega, show lucasU L 2 = L.p by simp [lucasU]]
    simp
  | one =>
    rw [show 2 * 1 + 2 = 4 by omega]
    refine ⟨L.p, by simp only [lucasU, pow_one, Nat.cast_add, Nat.cast_one]; ring⟩
  | more n ih1 ih2 =>
    obtain ⟨s, hs⟩ := ih2
    obtain ⟨t, ht⟩ := ih1
    have hW := lucasU_even_add_four L (2 * n + 2)
    rw [show 2 * (n + 2) + 2 = 2 * n + 2 + 4 by omega]
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by omega] at hs
    have he : (-1 : ℤ) ^ (n + 2) * ((n + 2 + 1 : ℕ) : ℤ) * L.q ^ (n + 2) =
        -2 * L.q * ((-1 : ℤ) ^ (n + 1) * ((n + 1 + 1 : ℕ) : ℤ) * L.q ^ (n + 1)) -
          L.q ^ 2 * ((-1 : ℤ) ^ n * ((n + 1 : ℕ) : ℤ) * L.q ^ n) := by
      simp only [pow_add, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨lucasU L (2 * n + 2 + 2) - 2 * L.q * s - L.q ^ 2 * t, ?_⟩
    linear_combination hW - L.p * he - 2 * L.q * hs - L.q ^ 2 * ht

/-- **A common divisor of a coprime pair divides one.** If an integer divides two integers
with `Int.gcd` equal to `1`, then it divides `1`. -/
private theorem dvd_one_of_dvd_of_gcd_eq_one {d a b : ℤ} (hda : d ∣ a) (hdb : d ∣ b)
    (h : Int.gcd a b = 1) : d ∣ 1 := by
  have hsum : d ∣ a * Int.gcdA a b + b * Int.gcdB a b :=
    dvd_add (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_left hdb _)
  rw [← Int.gcd_eq_gcd_ab, h] at hsum
  simpa using hsum

/-- **Coprimality of $U_{2n}/P$ and $P$.** Let $P$ and $Q$ be integers with $Q \ne 0$, $P \ne 0$
and $\gcd(P, Q) = 1$, and let $(U_n)$ be the Lucas sequence $U(P, Q)$. If $n$ is a positive
integer with $\gcd(n, P) = 1$, then $\gcd(U_{2n}/P, P) = 1$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 2.6, "in particular" claim
(`integers-2025-A107-lem-2-6`). -/
public theorem gcd_lucasU_two_mul_div_p_eq_one
    (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0)
    (n : ℕ) (hn : 0 < n) (hnP : Int.gcd n L.p = 1) :
    Int.gcd (lucasU L (2 * n) / L.p) L.p = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hdiv : L.p ∣ lucasU L (2 * (m + 1)) :=
    (p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 (m + 1)
  have hU : L.p * (lucasU L (2 * (m + 1)) / L.p) = lucasU L (2 * (m + 1)) :=
    Int.mul_ediv_cancel' hdiv
  have hcongr := lucasU_two_mul_sub L m
  rw [show 2 * m + 2 = 2 * (m + 1) by omega] at hcongr
  obtain ⟨T, hT⟩ := hcongr
  have hAP : L.p ∣ lucasU L (2 * (m + 1)) / L.p -
      (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) * L.q ^ m := by
    refine ⟨T, ?_⟩
    have hcancel : L.p * (lucasU L (2 * (m + 1)) / L.p -
        (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) * L.q ^ m) = L.p * (L.p * T) := by
      linear_combination hT + hU
    exact mul_left_cancel₀ hP hcancel
  have hnat : Nat.gcd (lucasU L (2 * (m + 1)) / L.p).natAbs L.p.natAbs = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hdivq
    have hqA : q ∣ (lucasU L (2 * (m + 1)) / L.p).natAbs :=
      dvd_trans hdivq (Nat.gcd_dvd_left _ _)
    have hqP : q ∣ L.p.natAbs := dvd_trans hdivq (Nat.gcd_dvd_right _ _)
    have hqA' : (q : ℤ) ∣ lucasU L (2 * (m + 1)) / L.p :=
      Int.dvd_natAbs.mp (by exact_mod_cast hqA)
    have hqP' : (q : ℤ) ∣ L.p := Int.dvd_natAbs.mp (by exact_mod_cast hqP)
    have hsub : (q : ℤ) ∣ lucasU L (2 * (m + 1)) / L.p -
        (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) * L.q ^ m := dvd_trans hqP' hAP
    have he' : (q : ℤ) ∣ (-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ) * L.q ^ m := by
      have h := dvd_sub hqA' hsub
      rwa [sub_sub_cancel] at h
    have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hprime.dvd_mul.mp he' with h12 | hQ
    · rcases hprime.dvd_mul.mp h12 with hneg | hmn
      · have h1 : (q : ℤ) ∣ 1 := dvd_neg.mp (hprime.dvd_of_dvd_pow hneg)
        have h1nat : q ∣ 1 := by exact_mod_cast h1
        rw [Nat.dvd_one] at h1nat
        have hlt := hq.one_lt
        omega
      · have h1 : (q : ℤ) ∣ 1 := dvd_one_of_dvd_of_gcd_eq_one hmn hqP' hnP
        have h1nat : q ∣ 1 := by exact_mod_cast h1
        rw [Nat.dvd_one] at h1nat
        have hlt := hq.one_lt
        omega
    · have hqQ : (q : ℤ) ∣ L.q := hprime.dvd_of_dvd_pow hQ
      have h1 : (q : ℤ) ∣ 1 := dvd_one_of_dvd_of_gcd_eq_one hqP' hqQ hcop
      have h1nat : q ∣ 1 := by exact_mod_cast h1
      rw [Nat.dvd_one] at h1nat
      have hlt := hq.one_lt
      omega
  exact hnat

/-- **Parity of $U_m$ and $U_{2m}/P$ and their coprimality to $D$.** Let $P$ and $Q$ be coprime
integers with $P \ne 0$ and $Q \ne 0$, let $U_n$ be the Lucas sequence $U(P, Q)$, and let
$D = P^2 - 4Q$. Let $m$ be an odd natural number with $\gcd(m, PQD) = 1$, and with $3 \nmid m$ if
$P$ and $Q$ are both odd. Then $U_m$ and $U_{2m}/P$ are odd, and each of them is coprime to $D$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 4.10 (`integers-2025-A107-lem-4-10`). -/
public theorem odd_lucasU_coprime_discr
    (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0)
    (m : ℕ) (hm : Odd m) (hmc : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m) :
    Odd (lucasU L m) ∧ Odd (lucasU L (2 * m) / L.p) ∧
      Int.gcd (lucasU L m) (L.p ^ 2 - 4 * L.q) = 1 ∧
      Int.gcd (lucasU L (2 * m) / L.p) (L.p ^ 2 - 4 * L.q) = 1 := by
  let D := L.p ^ 2 - 4 * L.q
  have hmc' : IsCoprime (m : ℤ) (L.p * L.q * D) := Int.isCoprime_iff_gcd_eq_one.mpr hmc
  have hmpos : 0 < m := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hquot : L.p * (lucasU L (2 * m) / L.p) = lucasU L (2 * m) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)
  have hpar := lucasU_mod_two L (by rw [hcop]; decide)
  have parity : Odd (lucasU L m) ∧ Odd (lucasU L (2 * m) / L.p) := by
    rcases Int.even_or_odd L.p with hp | hp
    · have hp₂ := even_iff_two_dvd.mp hp
      have hq : Odd L.q := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro hq₂
        have h := Int.dvd_gcd hp₂ hq₂
        rw [hcop] at h
        norm_num at h
      have hUc := gcd_lucasU_two_mul_div_p_eq_one L hcop hP m hmpos
        (Int.isCoprime_iff_gcd_eq_one.mp hmc'.of_mul_right_left.of_mul_right_left)
      constructor
      · rw [← Int.not_even_iff_odd, even_iff_two_dvd, (hpar.2.2.1 hp hq).1 m]
        exact even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hm)
      · rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro h₂
        have h := Int.dvd_gcd h₂ hp₂
        rw [hUc] at h
        norm_num at h
    · have hu (k : ℕ) (hk : 0 < k) (hk3 : Odd L.q → ¬ 3 ∣ k) : Odd (lucasU L k) := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        rcases Int.even_or_odd L.q with hq | hq
        · exact hpar.2.1 hp hq k hk
        · exact (hpar.2.2.2 hp hq k).not.mpr (hk3 hq)
      have h₂ := hu (2 * m) (by omega) (fun hq => by have := h3 hp hq; omega)
      rw [← hquot, Int.odd_mul] at h₂
      exact ⟨hu m hmpos (h3 hp), h₂.2⟩
  -- At an odd prime dividing D the characteristic polynomial has a nonzero double root.
  have no_odd_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hD : (ℓ : ℤ) ∣ D) :
      (¬ (ℓ : ℤ) ∣ lucasU L m) ∧ (¬ (ℓ : ℤ) ∣ lucasU L (2 * m) / L.p) := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have htwo : (2 : ZMod ℓ) ≠ 0 := by
      intro hz
      have hdiv : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hz
      exact hℓ2 ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hℓ.ne_one)
    have hPcop : IsCoprime L.p (ℓ : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
      ((gcd_p_discr_dvd_four L.p L.q hcop).2 ℓ (by exact_mod_cast hℓ.odd_of_ne_two hℓ2) hD)
    have hPunit : IsUnit (L.p : ZMod ℓ) := by
      simpa only [Int.cast_natCast, ZMod.natCast_self, isCoprime_zero_right] using
        hPcop.intCast (R := ZMod ℓ)
    have hDzero := (ZMod.intCast_zmod_eq_zero_iff_dvd D ℓ).mpr hD
    have hmunit : IsUnit (m : ZMod ℓ) := by
      simpa only [Int.cast_natCast, hDzero, isCoprime_zero_right] using
        hmc'.of_mul_right_right.intCast (R := ZMod ℓ)
    let c := (L.p : ZMod ℓ) / 2
    have hc : 2 * c = (L.p : ZMod ℓ) := by
      dsimp [c]
      field_simp
    have hcne : c ≠ 0 := div_ne_zero hPunit.ne_zero htwo
    have hsum : c + c = (L.p : ZMod ℓ) := by rw [← two_mul, hc]
    have hprod : c * c = (L.q : ZMod ℓ) := by
      have hD' : (L.p : ZMod ℓ) ^ 2 - 4 * (L.q : ZMod ℓ) = 0 := by
        simpa only [D, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using hDzero
      rw [← hc] at hD'
      have hfour : (4 : ZMod ℓ) ≠ 0 := by
        rw [show (4 : ZMod ℓ) = 2 * 2 by ring]
        exact mul_ne_zero htwo htwo
      apply mul_left_cancel₀ hfour
      linear_combination hD'
    have hU (n : ℕ) (hn : (n : ZMod ℓ) ≠ 0) : ¬ (ℓ : ℤ) ∣ lucasU L n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
        ((lucas_binet_formulas_of_field L c c hsum hprod).2 rfl n).1]
      exact mul_ne_zero hn (pow_ne_zero _ hcne)
    refine ⟨hU m hmunit.ne_zero, fun h => hU (2 * m) ?_ ?_⟩
    · exact_mod_cast mul_ne_zero htwo hmunit.ne_zero
    · rw [← hquot]
      exact dvd_mul_of_dvd_right h _
  have gcd_eq (a : ℤ) (ha : Odd a)
      (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ D → ¬ (ℓ : ℤ) ∣ a) :
      Int.gcd a D = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro ℓ hℓ hd
    have h := Int.natCast_dvd_natCast.mpr hd
    have hda := h.trans (Int.gcd_dvd_left a D)
    rcases eq_or_ne ℓ 2 with rfl | hne
    · exact (Int.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hda)
    · exact hodd ℓ hℓ hne (h.trans (Int.gcd_dvd_right a D)) hda
  exact ⟨parity.1, parity.2, gcd_eq _ parity.1 (fun ℓ hp hne hd => (no_odd_prime ℓ hp hne hd).1),
    gcd_eq _ parity.2 (fun ℓ hp hne hd => (no_odd_prime ℓ hp hne hd).2)⟩

end MetaMathlibExt
