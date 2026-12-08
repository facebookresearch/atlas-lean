/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.HoradamGeneralizedCatalanIdentity

/-!
# Multiplicativity from the Hecke recursion

A normalized arithmetic function satisfying the Hecke recursion at every prime is
multiplicative. If the correction factors come from a multiplicative monoid homomorphism,
the product at arbitrary positive arguments is a sum over their common divisors.

The proofs are adapted from an earlier formalization of Nicolas Templier,
*Large values of modular forms* (2013), arXiv:1207.6134v4.
-/

open scoped BigOperators

namespace ArithmeticFunction

/-- A normalized complex-valued arithmetic function satisfying the Hecke recursion is
multiplicative on coprime arguments. The prime correction factors can be arbitrary. -/
public theorem isMultiplicative_of_hecke_recursion {A : ArithmeticFunction ℂ} {D : ℕ → ℂ}
    (h1 : A 1 = 1) (hrec : ∀ q : ℕ, q.Prime → ∀ n : ℕ,
      A (q * n) = A q * A n - if q ∣ n then D q * A (n / q) else 0) :
    A.IsMultiplicative := by
  refine ⟨h1, ?_⟩
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [h1]
  | prime_pow q k hq hk =>
    intro n hcop
    have hqn : ¬q ∣ n := hq.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff hk q n).mp hcop)
    clear hcop hk
    induction k using Nat.twoStepInduction with
    | zero => simp [h1]
    | one => simpa [hqn] using hrec q hq n
    | more k ih0 ih1 =>
      have hqk : q ∣ q ^ (k + 1) := dvd_pow_self q (Nat.succ_ne_zero k)
      have hdiv : q ^ (k + 1) / q = q ^ k := by rw [pow_succ', Nat.mul_div_cancel_left _ hq.pos]
      have hdivn : q ^ (k + 1) * n / q = q ^ k * n := by
        rw [mul_comm (q ^ (k + 1)) n, Nat.mul_div_assoc _ hqk, hdiv, mul_comm]
      rw [pow_succ' q (k + 1), mul_assoc q, hrec q hq (q ^ (k + 1) * n), hrec q hq (q ^ (k + 1)),
        ite_eq_left (dvd_mul_of_dvd_left hqk n), ite_eq_left hqk, hdivn, hdiv, ih0, ih1]
      ring
  | coprime a b _ _ hab iha ihb =>
    intro n hcop
    obtain ⟨han, hbn⟩ := Nat.coprime_mul_iff_left.mp hcop
    rw [mul_assoc a, iha (hab.mul_right han), ihb hbn, iha hab, mul_assoc]

private lemma hecke_prime_pow {A : ArithmeticFunction ℂ} {D : ℕ → ℂ}
    (hrec : ∀ q : ℕ, q.Prime → ∀ n : ℕ,
      A (q * n) = A q * A n - if q ∣ n then D q * A (n / q) else 0)
    {q : ℕ} (hq : q.Prime) (k : ℕ) :
    A (q ^ (k + 2)) = A q * A (q ^ (k + 1)) - D q * A (q ^ k) := by
  rw [pow_succ' q (k + 1), hrec q hq, ite_eq_left (dvd_pow_self q (Nat.succ_ne_zero k)),
    pow_succ' q k, Nat.mul_div_cancel_left _ hq.pos]

private lemma second_order_product_sum (A : ℕ → ℂ) (x d : ℂ) (h0 : A 0 = 1) (h1 : A 1 = x)
    (hrec : ∀ n, A (n + 2) = x * A (n + 1) - d * A n) (r s : ℕ) (hrs : r ≤ s) :
    A r * A s = ∑ j ∈ Finset.range (r + 1), d ^ j * A (r + s - 2 * j) := by
  induction r generalizing s with
  | zero => simp [h0]
  | succ r ih =>
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hrs' : r ≤ s := by omega
      -- Shifting by one gives the fundamental Horadam sequence.
      let U : ℕ → ℂ
        | 0 => 0
        | n + 1 => A n
      have hU : ∀ n, U (n + 2) = x * U (n + 1) + (-d) * U n := by
        intro n
        cases n with
        | zero => simp [U, h0, h1]
        | succ n => simpa only [U, sub_eq_add_neg, neg_mul] using hrec n
      have hcat := MetaMathlibExt.horadam_generalized_catalan_identity
        x (-d) U U U hU hU hU rfl h0 1 (r + 1) (s + 1)
      have hind : 1 + (r + 1) + (s + 1) = (r + s + 2) + 1 := by omega
      rw [hind, Nat.add_comm 1 (r + 1), Nat.add_comm 1 (s + 1)] at hcat
      simp only [U, h0, pow_one, neg_neg, one_mul, zero_mul, sub_zero] at hcat
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, pow_succ]
      have hsum : (∑ j ∈ Finset.range (r + 1),
          d ^ j * d * A ((r + 1) + (s + 1) - 2 * (j + 1))) =
          d * ∑ j ∈ Finset.range (r + 1), d ^ j * A (r + s - 2 * j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have he : (r + 1) + (s + 1) - 2 * (j + 1) = r + s - 2 * j := by omega
        rw [he]
        ring
      rw [hsum, ← ih s hrs']
      have he : (r + 1) + (s + 1) = r + s + 2 := by omega
      rw [he]
      linear_combination hcat

private lemma hecke_prime_pow_product (A : ArithmeticFunction ℂ) (D : ℕ →* ℂ)
    (h1 : A 1 = 1)
    (hrec : ∀ q : ℕ, q.Prime → ∀ n : ℕ,
      A (q * n) = A q * A n - if q ∣ n then D q * A (n / q) else 0)
    (q : ℕ) (hq : q.Prime) (r s : ℕ) :
    A (q ^ r) * A (q ^ s) =
      ∑ d ∈ (Nat.gcd (q ^ r) (q ^ s)).divisors,
        D d * A ((q ^ r / d) * (q ^ s / d)) := by
  have hlocal : ∀ t, A (q ^ (t + 2)) = A q * A (q ^ (t + 1)) - D q * A (q ^ t) :=
    hecke_prime_pow hrec hq
  have hsum : ∀ r s, r ≤ s → A (q ^ r) * A (q ^ s) =
      ∑ j ∈ Finset.range (r + 1), (D q) ^ j * A (q ^ (r + s - 2 * j)) := by
    intro r s hrs
    exact second_order_product_sum (fun t ↦ A (q ^ t)) (A q) (D q)
      (by simpa using h1) (by simp) hlocal r s hrs
  wlog hrs : r ≤ s generalizing r s
  · have h := this s r (Nat.le_of_not_ge hrs)
    simpa only [mul_comm, Nat.gcd_comm] using h
  rw [Nat.gcd_eq_left (pow_dvd_pow q hrs), Nat.sum_divisors_prime_pow hq, hsum r s hrs]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hjs : j ≤ s := hjr.trans hrs
  rw [map_pow D, Nat.pow_div hjr hq.pos, Nat.pow_div hjs hq.pos, ← pow_add]
  rw [show r + s - 2 * j = r - j + (s - j) by omega]

private noncomputable def heckeCoefficientSum (A : ArithmeticFunction ℂ) (D : ℕ →* ℂ) (m n : ℕ) : ℂ :=
  ∑ d ∈ (Nat.gcd m n).divisors, D d * A ((m / d) * (n / d))

private lemma heckeCoefficientSum_cross_mul {A : ArithmeticFunction ℂ} (D : ℕ →* ℂ)
    (hA : A.IsMultiplicative) {a b c d : ℕ}
    (hab : a.Coprime b) (hcd : c.Coprime d) (had : a.Coprime d) (hbc : b.Coprime c) :
    heckeCoefficientSum A D (a * b) (c * d) =
      heckeCoefficientSum A D a c * heckeCoefficientSum A D b d := by
  classical
  have hg : (a.gcd c).Coprime (b.gcd d) := by simpa only [Nat.gcd_comm c a, Nat.gcd_comm d b] using hab.gcd_both c d
  have hgcd : (a * b).gcd (c * d) = a.gcd c * b.gcd d := by
    rw [hcd.gcd_mul, Nat.gcd_comm (a * b) c, hab.gcd_mul, Nat.gcd_comm (a * b) d, hab.gcd_mul,
      had.symm.gcd_eq_one, hbc.symm.gcd_eq_one, mul_one, one_mul, Nat.gcd_comm c a, Nat.gcd_comm d b]
  unfold heckeCoefficientSum
  rw [hgcd, hg.divisors_mul, Finset.sum_map]
  change (∑ x ∈ ((a.gcd c).divisors ×ˢ (b.gcd d).divisors).attach,
    D (x.val.1 * x.val.2) * A ((a * b / (x.val.1 * x.val.2)) *
      (c * d / (x.val.1 * x.val.2)))) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ ↦ D (x.1 * x.2) *
    A (a * b / (x.1 * x.2) * (c * d / (x.1 * x.2)))), Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  obtain ⟨hia, hic⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hi)
  obtain ⟨hjb, hjd⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hj)
  have hcop : ((a / i) * (c / i)).Coprime ((b / j) * (d / j)) :=
    ((hab.mul_right had).mul_left (hbc.symm.mul_right hcd)).of_dvd
      (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hia) (Nat.div_dvd_of_dvd hic))
      (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hjb) (Nat.div_dvd_of_dvd hjd))
  change D (i * j) * A ((a * b / (i * j)) * (c * d / (i * j))) =
    (D i * A (a / i * (c / i))) * (D j * A (b / j * (d / j)))
  rw [map_mul, ← Nat.div_mul_div_comm hia hjb, ← Nat.div_mul_div_comm hic hjd,
    mul_mul_mul_comm, hA.map_mul_of_coprime hcop]
  ring

/-- For a normalized arithmetic function (`A 1 = 1`) satisfying the Hecke recursion
with completely multiplicative correction factors, the product `A m * A n` at
positive arguments is the weighted sum
`∑ d ∈ (m.gcd n).divisors, D d * A (m * n / d ^ 2)` over the divisors of `m.gcd n`. -/
public theorem apply_mul_apply_eq_sum_divisors_gcd_of_hecke_recursion {A : ArithmeticFunction ℂ} (D : ℕ →* ℂ)
    (h1 : A 1 = 1) (hrec : ∀ q : ℕ, q.Prime → ∀ n : ℕ,
      A (q * n) = A q * A n - if q ∣ n then D q * A (n / q) else 0)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    A m * A n = ∑ d ∈ (m.gcd n).divisors, D d * A (m * n / d ^ 2) := by
  have hA := isMultiplicative_of_hecke_recursion h1 hrec
  calc
    A m * A n = heckeCoefficientSum A D m n := by
      induction m using Nat.recOnPrimePow generalizing n with
      | zero => exact (Nat.lt_irrefl 0 hm).elim
      | one => simp [heckeCoefficientSum, h1]
      | prime_pow_mul a q r hq hqa _ ih =>
        have ha : 0 < a := Nat.pos_of_mul_pos_left hm
        let j := n.factorization q
        let t := n / q ^ j
        have ht : 0 < t := Nat.ordCompl_pos q hn.ne'
        have hqt : q.Coprime t := Nat.coprime_ordCompl hq hn.ne'
        have hn' : q ^ j * t = n := Nat.ordProj_mul_ordCompl_eq_self n q
        have hqac : q.Coprime a := hq.coprime_iff_not_dvd.mpr hqa
        have hx := heckeCoefficientSum_cross_mul D hA (hqac.pow_left r) (hqt.pow_left j)
          (hqt.pow_left r) (hqac.pow_left j).symm
        have hpow : A (q ^ r) * A (q ^ j) = heckeCoefficientSum A D (q ^ r) (q ^ j) :=
          hecke_prime_pow_product A D h1 hrec q hq r j
        rw [hn'] at hx
        rw [hx, ← hpow, ← ih ha ht, hA.map_mul_of_coprime (hqac.pow_left r), ← hn',
          hA.map_mul_of_coprime (hqt.pow_left j)]
        ring
    _ = _ := by
      unfold heckeCoefficientSum
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdm, hdn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
      rw [Nat.div_mul_div_comm hdm hdn, pow_two]

end ArithmeticFunction
