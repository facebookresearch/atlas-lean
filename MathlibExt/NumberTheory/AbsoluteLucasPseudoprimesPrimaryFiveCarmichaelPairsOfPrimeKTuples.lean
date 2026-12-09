/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Primary and secondary 5-Carmichael numbers from prime quadruples

This module defines secondary D-Carmichael numbers in terms of the imported D-Carmichael
predicate and extended Lucas digit sum. The four linear forms in Theorem 8 give
two primary products and one secondary product whenever all four are prime, and
infinitely many prime quadruples under the stated prime k-tuples conjecture.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 8 (`integers-2026-A102-thm-8`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Secondary $D$-Carmichael number.** Let $D$ be an integer. A natural number $n$ is a
secondary $D$-Carmichael number when $n$ is a $D$-Carmichael number,
$|s_p(n) - \varepsilon_n| \le 2 (p - \varepsilon_p)$ for every prime $p \mid n$, and
$|s_p(n) - \varepsilon_n| > p - \varepsilon_p$ for some prime $p \mid n$, where
$\varepsilon_m = \left(\frac{D}{m}\right)$ is the Jacobi symbol and $s_p(n) = \sum_i c_i
\varepsilon_p^i$ is the extended digit sum of the base-$p$ expansion $n = \sum_i c_i p^i$.

In the paper's terms, $n$ has degree exactly two: the number $d_p$ with
$s_p(n) = \varepsilon_n + d_p (p - \varepsilon_p)$ satisfies $|d_p| \le 2$ for every prime
$p \mid n$ and $|d_p| > 1$ for some.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 3. -/
def IsSecondaryDCarmichael (D : ℤ) (n : ℕ) : Prop :=
  IsDCarmichael D n ∧
    (∀ p ∈ n.primeFactors, |lucasDigitSum D p n - jacobiSym D n| ≤ 2 * (p - jacobiSym D p)) ∧
    ∃ p ∈ n.primeFactors, p - jacobiSym D p < |lucasDigitSum D p n - jacobiSym D n|

private lemma signs (x : ℕ) :
    jacobiSym 5 (30 * x + 17) = -1 ∧ jacobiSym 5 (30 * x + 19) = 1 ∧
    jacobiSym 5 (180 * x + 107) = -1 ∧ jacobiSym 5 (180 * x + 109) = 1 := by
  have odd30 (b : ℕ) (hb : Odd b) : Odd (30 * x + b) := by
    obtain ⟨k, rfl⟩ := hb
    exact ⟨15 * x + k, by omega⟩
  have odd180 (b : ℕ) (hb : Odd b) : Odd (180 * x + b) := by
    obtain ⟨k, rfl⟩ := hb
    exact ⟨90 * x + k, by omega⟩
  have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1)
    (odd30 17 (by decide))
  have h2 := jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1)
    (odd30 19 (by decide))
  have h3 := jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1)
    (odd180 107 (by decide))
  have h4 := jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1)
    (odd180 109 (by decide))
  norm_num only [Nat.cast_ofNat] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [jacobiSym.mod_left] <;>
    norm_num [Int.add_emod, Int.mul_emod]
private lemma admissible : ∀ ℓ : ℕ, ℓ.Prime →
    ∃ x : ℤ, ¬ (ℓ : ℤ) ∣
      (([(30, 17), (30, 19), (180, 107), (180, 109)].map
        fun ab : ℤ × ℤ => ab.1 * x + ab.2).prod) := by
  intro ℓ hℓ
  by_cases h : (ℓ : ℤ) ∣ 3767149
  · refine ⟨2, ?_⟩
    norm_num
    intro h2
    have hc : IsCoprime (3767149 : ℤ) 1332316909 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      decide
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd' h h2)
    have := hℓ.two_le
    omega
  · exact ⟨0, by simpa using h⟩
private lemma five_carmichael (n : ℕ) (ho : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hc : IsCoprime (5 : ℤ) n) (hs : Squarefree n)
    (hd : ∀ p ∈ n.primeFactors, (p : ℤ) - jacobiSym 5 p ∣ (n : ℤ) - jacobiSym 5 n) :
    IsDCarmichael 5 n := by
  refine ⟨Or.inr (by decide), ho, h1, hnp, hc, ?_⟩
  intro params _ hdisc hQ
  have hall : ∀ p ∈ n.primeFactors,
      (p : ℤ) ∣ lucasU params ((n : ℤ) - jacobiSym 5 n).toNat := by
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hDp := hc.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn)
    have hQp := hQ.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn)
    have hp2 : p ≠ 2 := by
      intro h
      subst p
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpn)
    have ha : 0 ≤ (p : ℤ) - jacobiSym 5 p := by
      have := hpp.two_le
      have := jacobiSym.trichotomy 5 p
      omega
    have hb : 0 ≤ (n : ℤ) - jacobiSym 5 n := by
      have := jacobiSym.trichotomy 5 n
      omega
    have hd' := hd p hp
    rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb] at hd'
    exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hpp hp2 hDp params
      hdisc hQp (Int.natCast_dvd_natCast.mp hd')
  have hprod := Finset.prod_dvd_of_coprime (s := fun p : ℕ => (p : ℤ)) (t := n.primeFactors)
    (by
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr hpq).isCoprime) hall
  have he : (∏ p ∈ n.primeFactors, (p : ℤ)) = n := by
    rw [← Nat.cast_prod (R := ℤ) (fun p : ℕ => p) n.primeFactors]
    exact congrArg (fun k : ℕ => (k : ℤ)) (Nat.prod_primeFactors_of_squarefree hs)
  rwa [he] at hprod

private lemma digit_estimates (x : ℕ) (h2 : x ≠ 2) (h5 : x ≠ 5) :
    |lucasDigitSum 5 (30 * x + 17) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) - 1| ≤ (30 * x
      + 17) + 1 ∧
    |lucasDigitSum 5 (30 * x + 19) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) - 1| ≤ (30 * x
      + 19) - 1 ∧
    |lucasDigitSum 5 (180 * x + 107) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) - 1| ≤ (180 *
      x + 107) + 1 ∧
    |lucasDigitSum 5 (30 * x + 17) ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) - (-1)| ≤ (30 *
      x + 17) + 1 ∧
    |lucasDigitSum 5 (30 * x + 19) ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) - (-1)| ≤ (30 *
      x + 19) - 1 ∧
    |lucasDigitSum 5 (180 * x + 109) ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) - (-1)| ≤
      (180 * x + 109) - 1 ∧
    |lucasDigitSum 5 (30 * x + 17) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x +
      109)) - 1| ≤ 2 * ((30 * x + 17) + 1) ∧
    |lucasDigitSum 5 (30 * x + 19) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x +
      109)) - 1| ≤ 2 * ((30 * x + 19) - 1) ∧
    |lucasDigitSum 5 (180 * x + 107) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x +
      109)) - 1| ≤ 2 * ((180 * x + 107) + 1) ∧
    |lucasDigitSum 5 (180 * x + 109) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x +
      109)) - 1| ≤ 2 * ((180 * x + 109) - 1) ∧
    (30 * x + 19) - 1 < |lucasDigitSum 5 (30 * x + 19) ((30 * x + 17) * (30 * x + 19) * (180 * x +
      107) * (180 * x + 109)) - 1| := by
  obtain ⟨jp, jq, jr, js⟩ := signs x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases x with
    | zero => norm_num [lucasDigitSum, Nat.digits, Nat.digitsAux, List.mapIdx, List.mapIdx.go]
    | succ x =>
      have hof : Nat.ofDigits (30 * (x + 1) + 17) [0, 10, 17, 6] = ((30 * (x + 1) + 17) * (30 * (x +
        1) + 19) * (180 * (x + 1) + 107)) := by
        simp only [Nat.ofDigits, Nat.cast_id]
        ring
      have hd : Nat.digits (30 * (x + 1) + 17) ((30 * (x + 1) + 17) * (30 * (x + 1) + 19) * (180 *
        (x + 1) + 107)) = [0, 10, 17, 6] := by
        rw [← hof]
        refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> omega
        · simp
      rw [lucasDigitSum, hd, jp]
      norm_num [List.mapIdx, List.mapIdx.go]
      omega
  · have hof : Nat.ofDigits (30 * x + 19) [0, 14, 30 * x, 5] = ((30 * x + 17) * (30 * x + 19) * (180
      * x + 107)) := by
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
    have hd : Nat.digits (30 * x + 19) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) = [0, 14,
      30 * x, 5] := by
      rw [← hof]
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> omega
      · simp
    rw [lucasDigitSum, hd, jq]
    norm_num [List.mapIdx, List.mapIdx.go]
    rw [abs_of_nonneg (by omega)]
    omega
  · have hof : Nat.ofDigits (180 * x + 107) [0, 5 * x + 2, 5 * x + 3] = ((30 * x + 17) * (30 * x +
      19) * (180 * x + 107)) := by
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
    have hd : Nat.digits (180 * x + 107) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) = [0, 5 *
      x + 2, 5 * x + 3] := by
      rw [← hof]
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> omega
      · simp
    rw [lucasDigitSum, hd, jr]
    norm_num [List.mapIdx, List.mapIdx.go]
    omega
  · cases x with
    | zero => norm_num [lucasDigitSum, Nat.digits, Nat.digitsAux, List.mapIdx, List.mapIdx.go]
    | succ x =>
      have hof : Nat.ofDigits (30 * (x + 1) + 17) [0, 14, 19, 6] = ((30 * (x + 1) + 17) * (30 * (x +
        1) + 19) * (180 * (x + 1) + 109)) := by
        simp only [Nat.ofDigits, Nat.cast_id]
        ring
      have hd : Nat.digits (30 * (x + 1) + 17) ((30 * (x + 1) + 17) * (30 * (x + 1) + 19) * (180 *
        (x + 1) + 109)) = [0, 14, 19, 6] := by
        rw [← hof]
        refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> omega
        · simp
      rw [lucasDigitSum, hd, jp]
      norm_num [List.mapIdx, List.mapIdx.go]
      omega
  · have hof : Nat.ofDigits (30 * x + 19) [0, 10, 30 * x + 2, 5] = ((30 * x + 17) * (30 * x + 19) *
      (180 * x + 109)) := by
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
    have hd : Nat.digits (30 * x + 19) ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) = [0, 10,
      30 * x + 2, 5] := by
      rw [← hof]
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> omega
      · simp
    rw [lucasDigitSum, hd, jq]
    norm_num [List.mapIdx, List.mapIdx.go]
    rw [abs_of_nonneg (by omega)]
    omega
  · have hof : Nat.ofDigits (180 * x + 109) [0, 175 * x + 105, 5 * x + 2] = ((30 * x + 17) * (30 * x
      + 19) * (180 * x + 109)) := by
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
    have hd : Nat.digits (180 * x + 109) ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) = [0, 175
      * x + 105, 5 * x + 2] := by
      rw [← hof]
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> omega
      · simp
    rw [lucasDigitSum, hd, js]
    norm_num [List.mapIdx, List.mapIdx.go]
    rw [abs_of_nonneg (by omega)]
    omega
  · by_cases hx : x < 6
    · interval_cases x <;> first | contradiction | norm_num [lucasDigitSum, Nat.digits,
      Nat.digitsAux, List.mapIdx, List.mapIdx.go]
    · obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y + 6 := ⟨x - 6, by omega⟩
      have hof : Nat.ofDigits (30 * (y + 6) + 17) [0, 70, 179, 144, 36] = ((30 * (y + 6) + 17) * (30
        * (y + 6) + 19) * (180 * (y + 6) + 107) * (180 * (y + 6) + 109)) := by
        simp only [Nat.ofDigits, Nat.cast_id]
        ring
      have hd : Nat.digits (30 * (y + 6) + 17) ((30 * (y + 6) + 17) * (30 * (y + 6) + 19) * (180 *
        (y + 6) + 107) * (180 * (y + 6) + 109)) = [0, 70, 179, 144, 36] := by
        rw [← hof]
        refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp
      rw [lucasDigitSum, hd, jp]
      norm_num [List.mapIdx, List.mapIdx.go]
      omega
  · by_cases hx : x < 6
    · interval_cases x <;> first | contradiction | norm_num [lucasDigitSum, Nat.digits,
      Nat.digitsAux, List.mapIdx, List.mapIdx.go]
    · obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y + 6 := ⟨x - 6, by omega⟩
      have hof : Nat.ofDigits (30 * (y + 6) + 19) [0, 30 * y + 129, 178, 30 * y + 55, 35] = ((30 *
        (y + 6) + 17) * (30 * (y + 6) + 19) * (180 * (y + 6) + 107) * (180 * (y + 6) + 109)) := by
        simp only [Nat.ofDigits, Nat.cast_id]
        ring
      have hd : Nat.digits (30 * (y + 6) + 19) ((30 * (y + 6) + 17) * (30 * (y + 6) + 19) * (180 *
        (y + 6) + 107) * (180 * (y + 6) + 109)) = [0, 30 * y + 129, 178, 30 * y + 55, 35] := by
        rw [← hof]
        refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp
      rw [lucasDigitSum, hd, jq]
      norm_num [List.mapIdx, List.mapIdx.go]
      rw [abs_of_nonneg (by omega)]
      omega
  · have hof : Nat.ofDigits (180 * x + 107) [0, 10 * x + 4, 15 * x + 8, 5 * x + 3] = ((30 * x + 17)
      * (30 * x + 19) * (180 * x + 107) * (180 * x + 109)) := by
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
    have hd : Nat.digits (180 * x + 107) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x
      + 109)) = [0, 10 * x + 4, 15 * x + 8, 5 * x + 3] := by
      rw [← hof]
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> omega
      · simp
    rw [lucasDigitSum, hd, jr]
    norm_num [List.mapIdx, List.mapIdx.go]
    rw [abs_of_nonneg (by omega)]
    omega
  · have hof : Nat.ofDigits (180 * x + 109) [0, 10 * x + 8, 165 * x + 99, 5 * x + 2] = ((30 * x +
      17) * (30 * x + 19) * (180 * x + 107) * (180 * x + 109)) := by
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
    have hd : Nat.digits (180 * x + 109) ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x
      + 109)) = [0, 10 * x + 8, 165 * x + 99, 5 * x + 2] := by
      rw [← hof]
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> omega
      · simp
    rw [lucasDigitSum, hd, js]
    norm_num [List.mapIdx, List.mapIdx.go]
    rw [abs_of_nonneg (by omega)]
    omega
  · by_cases hx : x < 6
    · interval_cases x <;> first | contradiction | norm_num [lucasDigitSum, Nat.digits,
      Nat.digitsAux, List.mapIdx, List.mapIdx.go]
    · obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y + 6 := ⟨x - 6, by omega⟩
      have hof : Nat.ofDigits (30 * (y + 6) + 19) [0, 30 * y + 129, 178, 30 * y + 55, 35] = ((30 *
        (y + 6) + 17) * (30 * (y + 6) + 19) * (180 * (y + 6) + 107) * (180 * (y + 6) + 109)) := by
        simp only [Nat.ofDigits, Nat.cast_id]
        ring
      have hd : Nat.digits (30 * (y + 6) + 19) ((30 * (y + 6) + 17) * (30 * (y + 6) + 19) * (180 *
        (y + 6) + 107) * (180 * (y + 6) + 109)) = [0, 30 * y + 129, 178, 30 * y + 55, 35] := by
        rw [← hof]
        refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp
      rw [lucasDigitSum, hd, jq]
      norm_num [List.mapIdx, List.mapIdx.go]
      rw [abs_of_nonneg (by omega)]
      omega

private lemma carmichael_products (x : ℕ) (hp : (30 * x + 17).Prime)
    (hq : (30 * x + 19).Prime) (hr : (180 * x + 107).Prime)
    (hs : (180 * x + 109).Prime) :
    IsDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) ∧
    IsDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) ∧
    IsDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) *
      (180 * x + 109)) := by
  let p := 30 * x + 17
  let q := 30 * x + 19
  let r := 180 * x + 107
  let s := 180 * x + 109
  obtain ⟨jp, jq, jr, js⟩ := signs x
  have op : Odd p := hp.odd_of_ne_two (by omega)
  have oq : Odd q := hq.odd_of_ne_two (by omega)
  have or : Odd r := hr.odd_of_ne_two (by omega)
  have os : Odd s := hs.odd_of_ne_two (by omega)
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by dsimp [p, q]; omega)
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by dsimp [p, r]; omega)
  have cps : p.Coprime s := (Nat.coprime_primes hp hs).mpr (by dsimp [p, s]; omega)
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by dsimp [q, r]; omega)
  have cqs : q.Coprime s := (Nat.coprime_primes hq hs).mpr (by dsimp [q, s]; omega)
  have crs : r.Coprime s := (Nat.coprime_primes hr hs).mpr (by dsimp [r, s]; omega)
  have dp : IsCoprime (5 : ℤ) p := by
    have h : (5 : ℕ).Coprime p := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      norm_num [p, Nat.add_mod, Nat.mul_mod]
    simpa using h.isCoprime
  have dq : IsCoprime (5 : ℤ) q := by
    have h : (5 : ℕ).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      norm_num [q, Nat.add_mod, Nat.mul_mod]
    simpa using h.isCoprime
  have dr : IsCoprime (5 : ℤ) r := by
    have h : (5 : ℕ).Coprime r := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      norm_num [r, Nat.add_mod, Nat.mul_mod]
    simpa using h.isCoprime
  have ds : IsCoprime (5 : ℤ) s := by
    have h : (5 : ℕ).Coprime s := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
      norm_num [s, Nat.add_mod, Nat.mul_mod]
    simpa using h.isCoprime
  have j1 : jacobiSym 5 (p * q * r) = 1 := by
    rw [jacobiSym.mul_right' 5 (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      jacobiSym.mul_right' 5 hp.ne_zero hq.ne_zero]
    simp [jp, jq, jr]
  have j2 : jacobiSym 5 (p * q * s) = -1 := by
    rw [jacobiSym.mul_right' 5 (mul_ne_zero hp.ne_zero hq.ne_zero) hs.ne_zero,
      jacobiSym.mul_right' 5 hp.ne_zero hq.ne_zero]
    simp [jp, jq, js]
  have j4 : jacobiSym 5 (p * q * r * s) = 1 := by
    rw [jacobiSym.mul_right' 5 (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero)
      hr.ne_zero) hs.ne_zero, j1]
    simp [js]
  have pf1 : (p * q * r).primeFactors = {p, q, r} := by
    dsimp [p, q, r]
    rw [Nat.primeFactors_mul (by positivity) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hr.primeFactors]
    ext z
    simp
  have pf2 : (p * q * s).primeFactors = {p, q, s} := by
    dsimp [p, q, s]
    rw [Nat.primeFactors_mul (by positivity) hs.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hs.primeFactors]
    ext z
    simp
  have pf4 : (p * q * r * s).primeFactors = {p, q, r, s} := by
    rw [Nat.primeFactors_mul (by dsimp [p, q, r]; positivity) hs.ne_zero, pf1]
    dsimp [s]
    rw [hs.primeFactors]
    ext z
    simp
  have sq1 : Squarefree (p * q * r) := by
    rw [Nat.squarefree_mul (cpr.mul_left cqr), Nat.squarefree_mul cpq]
    exact ⟨⟨hp.prime.squarefree, hq.prime.squarefree⟩, hr.prime.squarefree⟩
  have sq2 : Squarefree (p * q * s) := by
    rw [Nat.squarefree_mul (cps.mul_left cqs), Nat.squarefree_mul cpq]
    exact ⟨⟨hp.prime.squarefree, hq.prime.squarefree⟩, hs.prime.squarefree⟩
  have sq4 : Squarefree (p * q * r * s) := by
    rw [Nat.squarefree_mul ((cps.mul_left cqs).mul_left crs)]
    exact ⟨sq1, hs.prime.squarefree⟩
  have c1 : IsCoprime (5 : ℤ) (p * q * r) := by
    simpa only [Nat.cast_mul] using (dp.mul_right dq).mul_right dr
  have c2 : IsCoprime (5 : ℤ) (p * q * s) := by
    simpa only [Nat.cast_mul] using (dp.mul_right dq).mul_right ds
  have c4 : IsCoprime (5 : ℤ) (p * q * r * s) := by
    simpa only [Nat.cast_mul] using ((dp.mul_right dq).mul_right dr).mul_right ds
  refine ⟨five_carmichael (p * q * r) ((op.mul oq).mul or) (lt_of_lt_of_le (by decide : 1 < 2 * 2 *
    2)
      (mul_le_mul_three hp.two_le hq.two_le hr.two_le))
    (by dsimp [p, q, r]; simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one, hr.ne_one]) c1 sq1 ?_,
    five_carmichael (p * q * s) ((op.mul oq).mul os) (lt_of_lt_of_le (by decide : 1 < 2 * 2 * 2)
      (mul_le_mul_three hp.two_le hq.two_le hs.two_le))
    (by dsimp [p, q, s]; simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one, hs.ne_one]) c2 sq2 ?_,
    five_carmichael (p * q * r * s) (((op.mul oq).mul or).mul os)
      (lt_of_lt_of_le (by decide : 1 < 2 * 2 * 2 * 2)
        (mul_le_mul' (mul_le_mul_three hp.two_le hq.two_le hr.two_le) hs.two_le))
      (by
        dsimp [p, q, r, s]
        simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one, hr.ne_one, hs.ne_one]) c4 sq4 ?_⟩
  · intro z hz
    rw [pf1] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [jp, j1]
      refine ⟨5400 * (x : ℤ) ^ 2 + 6450 * x + 1920, ?_⟩
      dsimp [p, q, r]
      ring
    · rw [jq, j1]
      refine ⟨5400 * (x : ℤ) ^ 2 + 6450 * x + 1920, ?_⟩
      dsimp [p, q, r]
      ring
    · rw [jr, j1]
      refine ⟨900 * (x : ℤ) ^ 2 + 1075 * x + 320, ?_⟩
      dsimp [p, q, r]
      ring
  · intro z hz
    rw [pf2] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [jp, j2]
      refine ⟨5400 * (x : ℤ) ^ 2 + 6510 * x + 1956, ?_⟩
      dsimp [p, q, s]
      ring
    · rw [jq, j2]
      refine ⟨5400 * (x : ℤ) ^ 2 + 6510 * x + 1956, ?_⟩
      dsimp [p, q, s]
      ring
    · rw [js, j2]
      refine ⟨900 * (x : ℤ) ^ 2 + 1085 * x + 326, ?_⟩
      dsimp [p, q, s]
      ring
  · intro z hz
    rw [pf4] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [jp, j4]
      refine ⟨972000 * (x : ℤ) ^ 3 + 1749600 * x ^ 2 + 1048650 * x + 209286, ?_⟩
      dsimp [p, q, r, s]
      ring
    · rw [jq, j4]
      refine ⟨972000 * (x : ℤ) ^ 3 + 1749600 * x ^ 2 + 1048650 * x + 209286, ?_⟩
      dsimp [p, q, r, s]
      ring
    · rw [jr, j4]
      refine ⟨162000 * (x : ℤ) ^ 3 + 291600 * x ^ 2 + 174775 * x + 34881, ?_⟩
      dsimp [p, q, r, s]
      ring
    · rw [js, j4]
      refine ⟨162000 * (x : ℤ) ^ 3 + 291600 * x ^ 2 + 174775 * x + 34881, ?_⟩
      dsimp [p, q, r, s]
      ring

private lemma prime_products (x : ℕ) (hp : (30 * x + 17).Prime)
    (hq : (30 * x + 19).Prime) (hr : (180 * x + 107).Prime)
    (hs : (180 * x + 109).Prime) :
    IsPrimaryDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) ∧
    IsPrimaryDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) ∧
    IsSecondaryDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) *
      (180 * x + 109)) := by
  let p := 30 * x + 17
  let q := 30 * x + 19
  let r := 180 * x + 107
  let s := 180 * x + 109
  obtain ⟨jp, jq, jr, js⟩ := signs x
  have j1 : jacobiSym 5 (p * q * r) = 1 := by
    rw [jacobiSym.mul_right' 5 (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      jacobiSym.mul_right' 5 hp.ne_zero hq.ne_zero]
    simp [jp, jq, jr]
  have j2 : jacobiSym 5 (p * q * s) = -1 := by
    rw [jacobiSym.mul_right' 5 (mul_ne_zero hp.ne_zero hq.ne_zero) hs.ne_zero,
      jacobiSym.mul_right' 5 hp.ne_zero hq.ne_zero]
    simp [jp, jq, js]
  have j4 : jacobiSym 5 (p * q * r * s) = 1 := by
    rw [jacobiSym.mul_right' 5 (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero)
      hr.ne_zero) hs.ne_zero, j1]
    simp [js]
  have pf1 : (p * q * r).primeFactors = {p, q, r} := by
    dsimp [p, q, r]
    rw [Nat.primeFactors_mul (by positivity) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hr.primeFactors]
    ext z
    simp
  have pf2 : (p * q * s).primeFactors = {p, q, s} := by
    dsimp [p, q, s]
    rw [Nat.primeFactors_mul (by positivity) hs.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hs.primeFactors]
    ext z
    simp
  have pf4 : (p * q * r * s).primeFactors = {p, q, r, s} := by
    rw [Nat.primeFactors_mul (by dsimp [p, q, r]; positivity) hs.ne_zero, pf1]
    dsimp [s]
    rw [hs.primeFactors]
    ext z
    simp
  have hcarm := carmichael_products x hp hq hr hs
  have h2 : x ≠ 2 := by
    intro h
    subst x
    norm_num at hp
  have h5 : x ≠ 5 := by
    intro h
    subst x
    norm_num at hq
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := digit_estimates x h2 h5
  refine ⟨⟨hcarm.1, ?_⟩, ⟨hcarm.2.1, ?_⟩, ⟨hcarm.2.2, ?_, ?_⟩⟩
  · intro z hz
    rw [pf1] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [jp, j1]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e1
    · rw [jq, j1]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e2
    · rw [jr, j1]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e3
  · intro z hz
    rw [pf2] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [jp, j2]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e4
    · rw [jq, j2]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e5
    · rw [js, j2]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e6
  · intro z hz
    rw [pf4] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [jp, j4]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e7
    · rw [jq, j4]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e8
    · rw [jr, j4]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e9
    · rw [js, j4]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e10
  · refine ⟨q, ?_, ?_⟩
    · rw [pf4]
      simp
    · rw [jq, j4]
      simpa only [p, q, r, s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        sub_neg_eq_add] using e11

/-! ## Results -/

/-- **Primary and secondary $5$-Carmichael numbers from prime quadruples.** Assume the prime
$k$-tuples conjecture (the paper's Conjecture 1) in the following form: for every finite list
of linear forms $a_i x + b_i$ with integers $a_i \ge 1$ and $b_i$ such that for every prime
$\ell$ there is an integer $x$ with $\ell \nmid \prod_i (a_i x + b_i)$, there are infinitely
many natural numbers $x$ at which every $a_i x + b_i$ is a positive prime.
For a natural number $x$ put $p = 30x + 17$, $q = 30x + 19$, $r = 180x + 107$ and
$s = 180x + 109$. Then, first, for every natural number $x$ with $p$, $q$, $r$ and $s$ all
prime, $pqr$ and $pqs$ are primary $5$-Carmichael numbers and $pqrs$ is a secondary
$5$-Carmichael number; and second, there are infinitely many natural numbers $x$ with $p$,
$q$, $r$ and $s$ all prime.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 8 (`integers-2026-A102-thm-8`). -/
public theorem primaryFiveCarmichael_pairs_of_primeKTuples
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    (∀ x : ℕ, (30 * x + 17).Prime → (30 * x + 19).Prime → (180 * x + 107).Prime →
      (180 * x + 109).Prime →
      IsPrimaryDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 107)) ∧
      IsPrimaryDCarmichael 5 ((30 * x + 17) * (30 * x + 19) * (180 * x + 109)) ∧
      IsSecondaryDCarmichael 5
        ((30 * x + 17) * (30 * x + 19) * (180 * x + 107) * (180 * x + 109))) ∧
    {x : ℕ | (30 * x + 17).Prime ∧ (30 * x + 19).Prime ∧ (180 * x + 107).Prime ∧
      (180 * x + 109).Prime}.Infinite
    := by
  refine ⟨prime_products, ?_⟩
  have hS := hk [(30, 17), (30, 19), (180, 107), (180, 109)] (by decide) admissible
  apply hS.mono
  intro x hx
  have h17 := (hx (30, 17) (by simp)).2
  have c17 : (30 : ℤ) * (x : ℤ) + 17 = ((30 * x + 17 : ℕ) : ℤ) := by
    norm_cast
  rw [c17, Int.natAbs_natCast] at h17
  have h19 := (hx (30, 19) (by simp)).2
  have c19 : (30 : ℤ) * (x : ℤ) + 19 = ((30 * x + 19 : ℕ) : ℤ) := by
    norm_cast
  rw [c19, Int.natAbs_natCast] at h19
  have h107 := (hx (180, 107) (by simp)).2
  have c107 : (180 : ℤ) * (x : ℤ) + 107 = ((180 * x + 107 : ℕ) : ℤ) := by
    norm_cast
  rw [c107, Int.natAbs_natCast] at h107
  have h109 := (hx (180, 109) (by simp)).2
  have c109 : (180 : ℤ) * (x : ℤ) + 109 = ((180 * x + 109 : ℕ) : ℤ) := by
    norm_cast
  rw [c109, Int.natAbs_natCast] at h109
  exact ⟨h17, h19, h107, h109⟩

end

end MetaMathlibExt
