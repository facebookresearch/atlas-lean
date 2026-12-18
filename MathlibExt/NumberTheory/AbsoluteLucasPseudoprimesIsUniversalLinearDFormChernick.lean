/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoPrimeDCarmichael
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryCarmichaelOfPrimeKTuples


/-!
# Chernick-type universal forms for three prime factors

This module defines universal linear $D$-forms. For primes $3 < p_1 < p_2 < p_3$ whose product
is $D$-Carmichael, let $g$ be the greatest common divisor of their local orders
$p_i - \left(\frac{D}{p_i}\right)$ and suppose the integers $c_i$ satisfying
$g c_i = p_i - \left(\frac{D}{p_i}\right)$ are pairwise coprime. Then
$$(D c_1^2 c_2 c_3 x + p_1)(D c_1 c_2^2 c_3 x + p_2)(D c_1 c_2 c_3^2 x + p_3)$$
is a universal $D$-form (`IsUniversalLinearDForm`) with respect to the signature
$(\varepsilon_1, \varepsilon_2, \varepsilon_3)$, where
$\varepsilon_i = \left(\frac{D}{p_i}\right)$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Section 1 and Theorem 5.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ## Absolute Lucas pseudoprimes -/

/-- **Universal $D$-forms.** Let $D$ be an integer, $\sigma$ a list of integers, and
$f(x) = (a_1 x + b_1) \cdots (a_k x + b_k)$ a product of linear factors with integer coefficients.
Then $f$ is a universal $D$-form with respect to $\sigma$ when: every factor has $a_i \ne 0$ and
$\gcd(a_i, b_i) = 1$; for every prime $\ell$ there is an integer $x$ with $\ell \nmid f(x)$; and
for every integer $x$ at which every factor $a_i x + b_i$ is a positive prime, the product $f(x)$
is $D$-Carmichael and the Jacobi symbols $\left(\frac{D}{p}\right)$, for $p$ running through the
prime factors of $f(x)$ in increasing order and counted with multiplicity, form the list $\sigma$.

Here $x$ ranges over all integers rather than $x \ge 0$, since forms such as $p + D x$ are
used with $D < 0$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Section 1 (definition of a universal `D`-form). -/
def IsUniversalLinearDForm (D : ℤ) (σ : List ℤ) (l : List (ℤ × ℤ)) : Prop :=
  (∀ ab ∈ l, ab.1 ≠ 0 ∧ Int.gcd ab.1 ab.2 = 1) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * (x : ℤ) + ab.2).prod) ∧
    ∀ x : ℤ, (∀ ab ∈ l, 0 < ab.1 * x + ab.2 ∧ (ab.1 * x + ab.2).natAbs.Prime) →
      IsDCarmichael D (l.map fun ab => (ab.1 * x + ab.2).natAbs).prod ∧
        ((l.map fun ab => (ab.1 * x + ab.2).natAbs).prod.primeFactorsList.map
          fun p => jacobiSym D p) = σ

private theorem no_fixed_prime {a₁ a₂ a₃ : ℤ} {p₁ p₂ p₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (hp₁ : 3 < p₁) (hp₂ : 3 < p₂) (hp₃ : 3 < p₃)
    (hc₁ : IsCoprime a₁ p₁) (hc₂ : IsCoprime a₂ p₂) (hc₃ : IsCoprime a₃ p₃)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (a₁ * x + p₁) * (a₂ * x + p₂) * (a₃ * x + p₃) := by
  by_cases hb : ¬ ℓ ∣ p₁ * p₂ * p₃
  · refine ⟨0, ?_⟩
    simpa only [mul_zero, zero_add, ← Nat.cast_mul, Int.natCast_dvd_natCast] using hb
  push Not at hb
  have hl3 : 3 < ℓ := by
    rcases hℓ.dvd_mul.mp hb with h | h
    · rcases hℓ.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hℓ h₁).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hℓ h₂).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hℓ h₃).mp h; omega
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let f (a : ℤ) (p : ℕ) : Polynomial (ZMod ℓ) := Polynomial.C (a : ZMod ℓ) * Polynomial.X +
    Polynomial.C (p : ZMod ℓ)
  have hf {a : ℤ} {p : ℕ} (hp : p.Prime) (hc : IsCoprime a p) : f a p ≠ 0 := by
    intro hz
    have ha : (a : ZMod ℓ) = 0 := by
      simpa [f] using congrArg (fun q : Polynomial (ZMod ℓ) => q.coeff 1) hz
    have hb : (p : ZMod ℓ) = 0 := by
      simpa [f] using congrArg (fun q : Polynomial (ZMod ℓ) => q.coeff 0) hz
    have hpd : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp hb
    have heq := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hpd
    subst p
    have had := (ZMod.intCast_zmod_eq_zero_iff_dvd a ℓ).mp ha
    have hu := hc.isUnit_of_dvd' had (dvd_refl (ℓ : ℤ))
    have hu := Int.isUnit_iff.mp hu
    have := hℓ.two_le
    omega
  let F := f a₁ p₁ * f a₂ p₂ * f a₃ p₃
  have hF : F ≠ 0 := mul_ne_zero (mul_ne_zero (hf h₁ hc₁) (hf h₂ hc₂)) (hf h₃ hc₃)
  have hd (a : ℤ) (p : ℕ) : (f a p).natDegree ≤ 1 := by
    exact Polynomial.natDegree_linear_le
  have hdeg : F.natDegree ≤ 3 := by
    have h12 := Polynomial.natDegree_mul_le (p := f a₁ p₁) (q := f a₂ p₂)
    have h123 := Polynomial.natDegree_mul_le (p := f a₁ p₁ * f a₂ p₂) (q := f a₃ p₃)
    have := hd a₁ p₁; have := hd a₂ p₂; have := hd a₃ p₃
    dsimp [F]
    omega
  by_contra! h
  apply hF
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F Function.injective_id
  · intro z
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (h x)
    simpa [F, f] using hz
  · simpa only [ZMod.card] using lt_of_le_of_lt hdeg hl3

private theorem three_prime_of_orders {D : ℤ} {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpq : p < q) (hqr : q < r) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hc : IsCoprime D (↑(p * q * r) : ℤ))
    (hdp : ((p : ℤ) - jacobiSym D p).toNat ∣
      ((↑(p * q * r) : ℤ) - jacobiSym D (p * q * r)).toNat)
    (hdq : ((q : ℤ) - jacobiSym D q).toNat ∣
      ((↑(p * q * r) : ℤ) - jacobiSym D (p * q * r)).toNat)
    (hdr : ((r : ℤ) - jacobiSym D r).toNat ∣
      ((↑(p * q * r) : ℤ) - jacobiSym D (p * q * r)).toNat) :
    IsDCarmichael D (p * q * r) := by
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  refine ⟨hD, ((hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two hq2)).mul
    (hr.odd_of_ne_two hr2), ?_, ?_, hc, ?_⟩
  · exact lt_of_lt_of_le (by decide : 1 < 2 * 2 * 2)
      (mul_le_mul_three hp.two_le hq.two_le hr.two_le)
  · simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one, hr.ne_one]
  · intro s _ hdisc hQ
    simp only [Nat.cast_mul, IsCoprime.mul_right_iff] at hc hQ
    rw [Nat.cast_mul]
    apply (cpr.mul_left cqr).isCoprime.mul_dvd
    · apply cpq.isCoprime.mul_dvd
      · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hp hp2 hc.1.1 s
          hdisc hQ.1.1 hdp
      · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hq hq2 hc.1.2 s
          hdisc hQ.1.2 hdq
    · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd hr hr2 hc.2 s
        hdisc hQ.2 hdr

private theorem parameter_even {D g c₁ c₂ c₃ h x : ℤ} {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h3 : 3 < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hc₁ : g * c₁ = p₁ - jacobiSym D p₁) (hc₂ : g * c₂ = p₂ - jacobiSym D p₂)
    (hc₁₂ : IsCoprime c₁ c₂)
    (pg₁ : (p₁ : ℤ) = c₁ * g + jacobiSym D p₁)
    (pg₂ : (p₂ : ℤ) = c₂ * g + jacobiSym D p₂)
    (pg₃ : (p₃ : ℤ) = c₃ * g + jacobiSym D p₃)
    (f₁ : (q₁ : ℤ) = c₁ * h + jacobiSym D p₁)
    (f₂ : (q₂ : ℤ) = c₂ * h + jacobiSym D p₂)
    (f₃ : (q₃ : ℤ) = c₃ * h + jacobiSym D p₃)
    (e₁ : jacobiSym D p₁ = 1 ∨ jacobiSym D p₁ = -1)
    (e₂ : jacobiSym D p₂ = 1 ∨ jacobiSym D p₂ = -1)
    (e₃ : jacobiSym D p₃ = 1 ∨ jacobiSym D p₃ = -1)
    (qp₁ : q₁.Prime) (qp₂ : q₂.Prime) (qp₃ : q₃.Prime)
    (hhpos : 0 < h) (hh : h = g + D * c₁ * c₂ * c₃ * x) : g % 2 = 0 ∧ h % 2 = 0 := by
  have om₁ := Nat.odd_iff.mp (h₁.odd_of_ne_two (by omega))
  have om₂ := Nat.odd_iff.mp (h₂.odd_of_ne_two (by omega))
  have ev₁ : (2 : ℤ) ∣ g * c₁ := by
    rw [hc₁]
    apply Int.dvd_of_emod_eq_zero
    rcases e₁ with e | e <;> rw [e] <;> omega
  have ev₂ : (2 : ℤ) ∣ g * c₂ := by
    rw [hc₂]
    apply Int.dvd_of_emod_eq_zero
    rcases e₂ with e | e <;> rw [e] <;> omega
  have dg : (2 : ℤ) ∣ g := by
    obtain ⟨u, v, huv⟩ := hc₁₂
    have heq : g = u * (g * c₁) + v * (g * c₂) := by linear_combination -g * huv
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ev₁ u) (dvd_mul_of_dvd_right ev₂ v)
  have gm := Int.emod_eq_zero_of_dvd dg
  have hm : h % 2 = 0 := by
    by_contra hn
    have hm1 : h % 2 = 1 := by omega
    have cm {c : ℤ} (hc : c ∈ ({c₁, c₂, c₃} : Finset ℤ)) : c % 2 = 1 := by
      have ce : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases ce with ce | ce
      · have hz : h % 2 = 0 := by
          rw [hh]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;>
            simp [Int.add_emod, Int.mul_emod, gm, ce]
        exact False.elim (hn hz)
      · exact ce
    have cm₁ := cm (c := c₁) (by simp)
    have cm₂ := cm (c := c₂) (by simp)
    have cm₃ := cm (c := c₃) (by simp)
    have even_q {q : ℕ} {c ε : ℤ} (hf : (q : ℤ) = c * h + ε)
        (hc : c % 2 = 1) (he : ε = 1 ∨ ε = -1) : q % 2 = 0 := by
      have hh := congrArg (fun z : ℤ => z % 2) hf
      rcases he with rfl | rfl <;>
        simp [Int.add_emod, Int.mul_emod, hc, hm1] at hh <;> omega
    have qm₁ := even_q f₁ cm₁ e₁
    have qm₂ := even_q f₂ cm₂ e₂
    have qm₃ := even_q f₃ cm₃ e₃
    have qt₁ : q₁ = 2 := qp₁.eq_two_or_odd'.resolve_right (by
      intro ho; have := Nat.odd_iff.mp ho; omega)
    have qt₂ : q₂ = 2 := qp₂.eq_two_or_odd'.resolve_right (by
      intro ho; have := Nat.odd_iff.mp ho; omega)
    have qt₃ : q₃ = 2 := qp₃.eq_two_or_odd'.resolve_right (by
      intro ho; have := Nat.odd_iff.mp ho; omega)
    have es : jacobiSym D p₁ = jacobiSym D p₂ ∨ jacobiSym D p₁ = jacobiSym D p₃ ∨
        jacobiSym D p₂ = jacobiSym D p₃ := by omega
    rcases es with es | es | es
    · have ce : c₁ = c₂ := mul_right_cancel₀ hhpos.ne' (by omega)
      rw [ce, es] at pg₁
      omega
    · have ce : c₁ = c₃ := mul_right_cancel₀ hhpos.ne' (by omega)
      rw [ce, es] at pg₁
      omega
    · have ce : c₂ = c₃ := mul_right_cancel₀ hhpos.ne' (by omega)
      rw [ce, es] at pg₂
      omega
  exact ⟨gm, hm⟩

private theorem ordered_factors {D g h : ℤ} (hgpos : 0 < g) (hhpos : 0 < h)
    (gm : g % 2 = 0) (hm : h % 2 = 0) {p q u v : ℕ} {c d : ℤ}
    (hpq : p < q) (hp : (p : ℤ) = c * g + jacobiSym D p)
    (hq : (q : ℤ) = d * g + jacobiSym D q)
    (fu : (u : ℤ) = c * h + jacobiSym D p)
    (fv : (v : ℤ) = d * h + jacobiSym D q)
    (ep : jacobiSym D p = 1 ∨ jacobiSym D p = -1)
    (eq : jacobiSym D q = 1 ∨ jacobiSym D q = -1)
    (ju : jacobiSym D u = jacobiSym D p) (jv : jacobiSym D v = jacobiSym D q) :
    u < v := by
  have g2 : 2 ≤ g := by omega
  have h2 : 2 ≤ h := by omega
  have epb : -1 ≤ jacobiSym D p ∧ jacobiSym D p ≤ 1 := by omega
  have eqb : -1 ≤ jacobiSym D q ∧ jacobiSym D q ≤ 1 := by omega
  have pqz : (p : ℤ) < q := by exact_mod_cast hpq
  have cd : c ≤ d := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right (by omega : d + 1 ≤ c) hgpos.le
    nlinarith only [hp, hq, pqz, hh, g2, epb.1, eqb.2]
  have uv : u ≤ v := by
    by_cases he : c = d
    · rw [he] at hp fu
      omega
    · have hh := mul_le_mul_of_nonneg_right (by omega : c + 1 ≤ d) hhpos.le
      have uvz : (u : ℤ) ≤ v := by nlinarith only [fu, fv, hh, h2, epb.2, eqb.1]
      exact_mod_cast uvz
  have une : u ≠ v := by
    intro he
    have ej : jacobiSym D p = jacobiSym D q := by rw [← ju, ← jv, he]
    have ce : c = d := mul_right_cancel₀ hhpos.ne' (by omega)
    rw [ce, ej] at hp
    omega
  omega

/-! ## Results -/

/-- **Chernick-type universal forms for three prime factors.** Let $D$ be an integer and let
$3 < p_1 < p_2 < p_3$ be primes such that $p_1 p_2 p_3$ is $D$-Carmichael, and write
$\varepsilon_i = \left(\frac{D}{p_i}\right)$ for the Jacobi symbols. Let $g$ be the greatest common
divisor of $p_1 - \varepsilon_1$, $p_2 - \varepsilon_2$ and $p_3 - \varepsilon_3$, and let
$c_1, c_2, c_3$ be pairwise coprime integers with $g c_i = p_i - \varepsilon_i$ for each $i$. Then
$$(D c_1^2 c_2 c_3 x + p_1)(D c_1 c_2^2 c_3 x + p_2)(D c_1 c_2 c_3^2 x + p_3)$$
is a universal $D$-form with respect to the signature
$(\varepsilon_1, \varepsilon_2, \varepsilon_3)$.

Being $D$-Carmichael includes the condition $D \equiv 0$ or $1 \pmod 4$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 5 (`integers-2026-A102-thm-5`). -/
public theorem isUniversalLinearDForm_chernick {D : ℤ} {p₁ p₂ p₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h3 : 3 < p₁)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (hC : IsDCarmichael D (p₁ * p₂ * p₃))
    {g c₁ c₂ c₃ : ℤ}
    (hg : g = Int.gcd (Int.gcd (p₁ - jacobiSym D p₁) (p₂ - jacobiSym D p₂))
      (p₃ - jacobiSym D p₃))
    (hc₁ : g * c₁ = p₁ - jacobiSym D p₁) (hc₂ : g * c₂ = p₂ - jacobiSym D p₂)
    (hc₃ : g * c₃ = p₃ - jacobiSym D p₃)
    (hc₁₂ : IsCoprime c₁ c₂) (hc₁₃ : IsCoprime c₁ c₃) (hc₂₃ : IsCoprime c₂ c₃) :
    IsUniversalLinearDForm D [jacobiSym D p₁, jacobiSym D p₂, jacobiSym D p₃]
      [(D * c₁ ^ 2 * c₂ * c₃, p₁), (D * c₁ * c₂ ^ 2 * c₃, p₂), (D * c₁ * c₂ * c₃ ^ 2, p₃)]
    := by
  have cp12 := (Nat.coprime_primes h₁ h₂).mpr h12.ne
  have cp13 := (Nat.coprime_primes h₁ h₃).mpr (h12.trans h23).ne
  have cp23 := (Nat.coprime_primes h₂ h₃).mpr h23.ne
  have cop := hC.2.2.2.2.1
  have cop' := cop
  simp only [Nat.cast_mul, IsCoprime.mul_right_iff] at cop'
  have e₁ := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp cop'.1.1)
  have e₂ := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp cop'.1.2)
  have e₃ := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp cop'.2)
  have hgpos : 0 < g := by
    have hg0 : 0 ≤ g := by rw [hg]; exact_mod_cast Nat.zero_le _
    by_contra! hn
    have hz : g = 0 := by omega
    rw [hz, zero_mul] at hc₁
    omega
  have cg₁ : 0 < c₁ := by
    have : 0 < g * c₁ := by omega
    exact (mul_pos_iff.mp this).resolve_right (by omega) |>.2
  have cg₂ : 0 < c₂ := by
    have : 0 < g * c₂ := by omega
    exact (mul_pos_iff.mp this).resolve_right (by omega) |>.2
  have cg₃ : 0 < c₃ := by
    have : 0 < g * c₃ := by omega
    exact (mul_pos_iff.mp this).resolve_right (by omega) |>.2
  have pg₁ : (p₁ : ℤ) = c₁ * g + jacobiSym D p₁ := by nlinarith only [hc₁]
  have pg₂ : (p₂ : ℤ) = c₂ * g + jacobiSym D p₂ := by nlinarith only [hc₂]
  have pg₃ : (p₃ : ℤ) = c₃ * g + jacobiSym D p₃ := by nlinarith only [hc₃]
  have total {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hmp : m.Coprime p)
      (h : IsDCarmichael D (m * p)) :
      (p : ℤ) - jacobiSym D p ∣ (↑(m * p) : ℤ) - jacobiSym D (m * p) := by
    have hd := threeQR_isDCarmichael_iff.cofactor_dvd hp hmp h
    have hj := jacobiSym.mul_right' D hm hp.ne_zero
    have he : (↑(m * p) : ℤ) - jacobiSym D (m * p) =
        (m : ℤ) * (p - jacobiSym D p) + jacobiSym D p * (m - jacobiSym D m) := by
      rw [Nat.cast_mul, hj]
      ring
    rw [he]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
  have jd : jacobiSym D (p₁ * p₂ * p₃) =
      jacobiSym D p₁ * jacobiSym D p₂ * jacobiSym D p₃ := by
    rw [jacobiSym.mul_right' D (mul_ne_zero h₁.ne_zero h₂.ne_zero) h₃.ne_zero,
      jacobiSym.mul_right' D h₁.ne_zero h₂.ne_zero]
  have d₁ := total h₁ (mul_ne_zero h₂.ne_zero h₃.ne_zero) (cp12.symm.mul_left cp13.symm)
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hC)
  have d₂ := total h₂ (mul_ne_zero h₁.ne_zero h₃.ne_zero) (cp12.mul_left cp23.symm)
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hC)
  have d₃ := total h₃ (mul_ne_zero h₁.ne_zero h₂.ne_zero) (cp13.mul_left cp23) hC
  have gd : ∀ c ∈ ({c₁, c₂, c₃} : Finset ℤ), c * g ∣
      (c₁ * g + jacobiSym D p₁) * (c₂ * g + jacobiSym D p₂) *
        (c₃ * g + jacobiSym D p₃) - jacobiSym D p₁ * jacobiSym D p₂ * jacobiSym D p₃ := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    have dd₁ : c₁ * g ∣ (↑(p₁ * p₂ * p₃) : ℤ) - jacobiSym D (p₁ * p₂ * p₃) := by
      simpa only [← hc₁, mul_comm, Nat.cast_mul, mul_left_comm, mul_assoc] using d₁
    have dd₂ : c₂ * g ∣ (↑(p₁ * p₂ * p₃) : ℤ) - jacobiSym D (p₁ * p₂ * p₃) := by
      simpa only [← hc₂, mul_comm, Nat.cast_mul, mul_left_comm, mul_assoc] using d₂
    have dd₃ : c₃ * g ∣ (↑(p₁ * p₂ * p₃) : ℤ) - jacobiSym D (p₁ * p₂ * p₃) := by
      simpa only [← hc₃, mul_comm] using d₃
    rw [← pg₁, ← pg₂, ← pg₃, ← jd, ← Nat.cast_mul, ← Nat.cast_mul]
    rcases hc with rfl | rfl | rfl
    · exact dd₁
    · exact dd₂
    · exact dd₃
  have cc {c : ℤ} (hc : c ∈ ({c₁, c₂, c₃} : Finset ℤ)) :
      IsCoprime c (↑(p₁ * p₂ * p₃) : ℤ) := by
    have dd := dvd_trans (dvd_mul_right c g) (gd c hc)
    rw [← pg₁, ← pg₂, ← pg₃, ← jd, ← Nat.cast_mul, ← Nat.cast_mul] at dd
    have cu : IsCoprime ((↑(p₁ * p₂ * p₃) : ℤ) - jacobiSym D (p₁ * p₂ * p₃))
        (↑(p₁ * p₂ * p₃) : ℤ) := by
      rw [jd]
      rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;> rcases e₃ with e₃ | e₃ <;>
        simp only [e₁, e₂, e₃, mul_one, mul_neg_one, neg_neg,
          sub_neg_eq_add] <;>
        first | exact IsCoprime.sub_one_left_of_dvd (dvd_refl _) |
          exact IsCoprime.add_one_left_of_dvd (dvd_refl _)
    exact cu.of_isCoprime_of_dvd_left dd
  have cc₁ := cc (c := c₁) (by simp)
  have cc₂ := cc (c := c₂) (by simp)
  have cc₃ := cc (c := c₃) (by simp)
  simp only [Nat.cast_mul, IsCoprime.mul_right_iff] at cc₁ cc₂ cc₃
  have hD0 : D ≠ 0 := by
    intro hz
    rw [hz] at cop
    have hu := isCoprime_zero_left.mp cop
    have hu := Int.isUnit_iff.mp hu
    have hprod := mul_le_mul_three h₁.two_le h₂.two_le h₃.two_le
    omega
  have sc₁ : IsCoprime (D * c₁ ^ 2 * c₂ * c₃) p₁ :=
    ((cop'.1.1.mul_left (cc₁.1.1.pow_left)).mul_left cc₂.1.1).mul_left cc₃.1.1
  have sc₂ : IsCoprime (D * c₁ * c₂ ^ 2 * c₃) p₂ :=
    ((cop'.1.2.mul_left cc₁.1.2).mul_left (cc₂.1.2.pow_left)).mul_left cc₃.1.2
  have sc₃ : IsCoprime (D * c₁ * c₂ * c₃ ^ 2) p₃ :=
    ((cop'.2.mul_left cc₁.2).mul_left cc₂.2).mul_left (cc₃.2.pow_left)
  refine ⟨?_, ?_, ?_⟩
  · intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl
    · exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 (pow_ne_zero _ cg₁.ne'))
        cg₂.ne') cg₃.ne', Int.isCoprime_iff_gcd_eq_one.mp sc₁⟩
    · exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 cg₁.ne') (pow_ne_zero _ cg₂.ne'))
        cg₃.ne', Int.isCoprime_iff_gcd_eq_one.mp sc₂⟩
    · exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 cg₁.ne') cg₂.ne')
        (pow_ne_zero _ cg₃.ne'), Int.isCoprime_iff_gcd_eq_one.mp sc₃⟩
  · intro ℓ hℓ
    simpa [mul_assoc] using no_fixed_prime h₁ h₂ h₃ h3 (h3.trans h12) (h3.trans (h12.trans h23))
      sc₁ sc₂ sc₃ ℓ hℓ
  · intro x hx
    have v₁ := hx (D * c₁ ^ 2 * c₂ * c₃, p₁) (by simp)
    have v₂ := hx (D * c₁ * c₂ ^ 2 * c₃, p₂) (by simp)
    have v₃ := hx (D * c₁ * c₂ * c₃ ^ 2, p₃) (by simp)
    dsimp at v₁ v₂ v₃
    let q₁ := (D * c₁ ^ 2 * c₂ * c₃ * x + p₁).natAbs
    let q₂ := (D * c₁ * c₂ ^ 2 * c₃ * x + p₂).natAbs
    let q₃ := (D * c₁ * c₂ * c₃ ^ 2 * x + p₃).natAbs
    have qv₁ : (q₁ : ℤ) = D * c₁ ^ 2 * c₂ * c₃ * x + p₁ :=
      Int.natAbs_of_nonneg v₁.1.le
    have qv₂ : (q₂ : ℤ) = D * c₁ * c₂ ^ 2 * c₃ * x + p₂ :=
      Int.natAbs_of_nonneg v₂.1.le
    have qv₃ : (q₃ : ℤ) = D * c₁ * c₂ * c₃ ^ 2 * x + p₃ :=
      Int.natAbs_of_nonneg v₃.1.le
    have qp₁ : q₁.Prime := v₁.2
    have qp₂ : q₂.Prime := v₂.2
    have qp₃ : q₃.Prime := v₃.2
    let h := g + D * c₁ * c₂ * c₃ * x
    have f₁ : (q₁ : ℤ) = c₁ * h + jacobiSym D p₁ := by
      dsimp [h]
      linear_combination qv₁ - hc₁
    have f₂ : (q₂ : ℤ) = c₂ * h + jacobiSym D p₂ := by
      dsimp [h]
      linear_combination qv₂ - hc₂
    have f₃ : (q₃ : ℤ) = c₃ * h + jacobiSym D p₃ := by
      dsimp [h]
      linear_combination qv₃ - hc₃
    have hhpos : 0 < h := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos cg₁.le hn
      have := qp₁.two_le
      omega
    obtain ⟨gm, hm⟩ := parameter_even h₁ h₂ h3 h12 h23 hc₁ hc₂ hc₁₂
      pg₁ pg₂ pg₃ f₁ f₂ f₃ e₁ e₂ e₃ qp₁ qp₂ qp₃ hhpos rfl
    have odd_q {q : ℕ} {c ε : ℤ} (hf : (q : ℤ) = c * h + ε)
        (he : ε = 1 ∨ ε = -1) : q ≠ 2 := by
      have hh := congrArg (fun z : ℤ => z % 2) hf
      rcases he with rfl | rfl <;> simp [Int.add_emod, Int.mul_emod, hm] at hh <;> omega
    have qn₁ := odd_q f₁ e₁
    have qn₂ := odd_q f₂ e₂
    have qn₃ := odd_q f₃ e₃
    have js₁ := jacobiSym_prime_add_mul_eq h₁ (by omega) qp₁ qn₁ hC.1 cop'.1.1
      (x := c₁ ^ 2 * c₂ * c₃ * x) (by rw [qv₁]; ring)
    have js₂ := jacobiSym_prime_add_mul_eq h₂ (by omega) qp₂ qn₂ hC.1 cop'.1.2
      (x := c₁ * c₂ ^ 2 * c₃ * x) (by rw [qv₂]; ring)
    have js₃ := jacobiSym_prime_add_mul_eq h₃ (by omega) qp₃ qn₃ hC.1 cop'.2
      (x := c₁ * c₂ * c₃ ^ 2 * x) (by rw [qv₃]; ring)
    have oq12 := ordered_factors hgpos hhpos gm hm h12 pg₁ pg₂ f₁ f₂ e₁ e₂ js₁ js₂
    have oq23 := ordered_factors hgpos hhpos gm hm h23 pg₂ pg₃ f₂ f₃ e₂ e₃ js₂ js₃
    have qc₁ : IsCoprime D (q₁ : ℤ) := by
      rw [qv₁]
      convert cop'.1.1.add_mul_right_right (c₁ ^ 2 * c₂ * c₃ * x) using 1; ring
    have qc₂ : IsCoprime D (q₂ : ℤ) := by
      rw [qv₂]
      convert cop'.1.2.add_mul_right_right (c₁ * c₂ ^ 2 * c₃ * x) using 1; ring
    have qc₃ : IsCoprime D (q₃ : ℤ) := by
      rw [qv₃]
      convert cop'.2.add_mul_right_right (c₁ * c₂ * c₃ ^ 2 * x) using 1; ring
    have jc : jacobiSym D (q₁ * q₂ * q₃) =
        jacobiSym D p₁ * jacobiSym D p₂ * jacobiSym D p₃ := by
      rw [jacobiSym.mul_right' D (mul_ne_zero qp₁.ne_zero qp₂.ne_zero) qp₃.ne_zero,
        jacobiSym.mul_right' D qp₁.ne_zero qp₂.ne_zero, js₁, js₂, js₃]
    have hhg : h ≡ g [ZMOD c₁ * c₂ * c₃] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-D * x, ?_⟩
      dsimp [h]
      ring
    have dd := mul_dvd_prod_sub_sign_of_modEq e₁ e₂ e₃ cg₁ cg₂ cg₃
      hc₁₂ hc₁₃ hc₂₃ hgpos.ne' gd hhpos.ne' hhg
    have dd₁ := dd c₁ (by simp)
    have dd₂ := dd c₂ (by simp)
    have dd₃ := dd c₃ (by simp)
    rw [← f₁, ← f₂, ← f₃] at dd₁ dd₂ dd₃
    have dN {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a ∣ b) :
        a.toNat ∣ b.toNat := by
      apply Int.natCast_dvd_natCast.mp
      simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] using hd
    have Npos : 0 ≤ (↑(q₁ * q₂ * q₃) : ℤ) - jacobiSym D (q₁ * q₂ * q₃) := by
      have := mul_le_mul_three qp₁.two_le qp₂.two_le qp₃.two_le
      rw [jc]
      rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;> rcases e₃ with e₃ | e₃ <;>
        norm_num only [e₁, e₂, e₃] <;> omega
    have nd₁ : ((q₁ : ℤ) - jacobiSym D q₁).toNat ∣
        ((↑(q₁ * q₂ * q₃) : ℤ) - jacobiSym D (q₁ * q₂ * q₃)).toNat := by
      apply dN (by rw [js₁]; have := qp₁.two_le; omega) Npos
      convert dd₁ using 1
      · rw [js₁]; omega
      · rw [jc, Nat.cast_mul, Nat.cast_mul]
    have nd₂ : ((q₂ : ℤ) - jacobiSym D q₂).toNat ∣
        ((↑(q₁ * q₂ * q₃) : ℤ) - jacobiSym D (q₁ * q₂ * q₃)).toNat := by
      apply dN (by rw [js₂]; have := qp₂.two_le; omega) Npos
      convert dd₂ using 1
      · rw [js₂]; omega
      · rw [jc, Nat.cast_mul, Nat.cast_mul]
    have nd₃ : ((q₃ : ℤ) - jacobiSym D q₃).toNat ∣
        ((↑(q₁ * q₂ * q₃) : ℤ) - jacobiSym D (q₁ * q₂ * q₃)).toNat := by
      apply dN (by rw [js₃]; have := qp₃.two_le; omega) Npos
      convert dd₃ using 1
      · rw [js₃]; omega
      · rw [jc, Nat.cast_mul, Nat.cast_mul]
    have carm := three_prime_of_orders qp₁ qp₂ qp₃ qn₁ qn₂ qn₃ oq12 oq23 hC.1
      (by simpa only [Nat.cast_mul] using (qc₁.mul_right qc₂).mul_right qc₃) nd₁ nd₂ nd₃
    have pf : (q₁ * q₂ * q₃).primeFactorsList = [q₁, q₂, q₃] := by
      have perm := Nat.primeFactorsList_unique (n := q₁ * q₂ * q₃) (l := [q₁, q₂, q₃])
        (by simp [mul_assoc]) (by simp [qp₁, qp₂, qp₃])
      exact (perm.eq_of_pairwise' (r := (· ≤ ·)) (by simp; omega)
        (Nat.isChain_primeFactorsList _).pairwise).symm
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change IsDCarmichael D (q₁ * (q₂ * q₃)) ∧
      ((q₁ * (q₂ * q₃)).primeFactorsList.map fun p => jacobiSym D p) =
        [jacobiSym D p₁, jacobiSym D p₂, jacobiSym D p₃]
    simpa only [← mul_assoc, pf, List.map_cons, List.map_nil, js₁, js₂, js₃] using
      And.intro carm (by rfl : [jacobiSym D p₁, jacobiSym D p₂, jacobiSym D p₃] =
        [jacobiSym D p₁, jacobiSym D p₂, jacobiSym D p₃])

end

end MetaMathlibExt
