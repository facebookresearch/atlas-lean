/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.NumberTheory.GaussianIntPrimeBasics

/-!
# Square differences of prime-pair powers

For a zero second exponent we factor a sum of two squares over the Gaussian integers.
For positive exponents, elementary congruences and a factorization over the naturals suffice.
-/

namespace MetaMathlibExt
namespace prime_pair_pow_sub_pow_eq_sq_iff

-- At each squaring, the exact power of two in the real deviation increases by one.
private theorem exists_odd_re_of_pow_two_pow (v : GaussianInt) (hv : Odd v.re) (s : ℕ) :
    ∃ w : GaussianInt, Odd w.re ∧
      (1 + 4 * v) ^ (2 ^ s) = 1 + (4 * (2 : GaussianInt) ^ s) * w := by
  induction s with
  | zero => exact ⟨v, hv, by simp⟩
  | succ s ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨w + 2 * ((2 : GaussianInt) ^ s * w ^ 2), ?_, ?_⟩
    · generalize (2 : GaussianInt) ^ s * w ^ 2 = u
      simpa [two_mul] using hw.add_even (Even.add_self u.re)
    · rw [pow_succ 2 s, pow_mul, he, pow_succ]
      ring

-- An odd number of factors preserves the odd real coefficient of the deviation.
private theorem exists_re_emod_two_of_pow (d : ℤ) (w : GaussianInt) (hw : Odd w.re) (t : ℕ) :
    ∃ v : GaussianInt, v.re % 2 = (t : ℤ) % 2 ∧
      (1 + (2 * (d : GaussianInt)) * w) ^ t = 1 + (2 * (d : GaussianInt)) * v := by
  induction t with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨v + w + 2 * ((d : GaussianInt) * v * w), ?_, ?_⟩
    · generalize (d : GaussianInt) * v * w = u
      simp only [two_mul, Zsqrtd.re_add, Nat.cast_succ]
      obtain ⟨k, hk⟩ := hw
      omega
    · rw [pow_succ, he]
      ring

private theorem eq_zero_of_re_pow_eq_one_or_neg_one (a : ℤ) (ha : Odd a) (k : ℕ)
    (h : ((⟨1, 2 * a⟩ : GaussianInt) ^ (2 * k + 1)).re = 1 ∨
      ((⟨1, 2 * a⟩ : GaussianInt) ^ (2 * k + 1)).re = -1) : k = 0 := by
  by_contra hk
  obtain ⟨s, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  let b : GaussianInt := ⟨1, 2 * a⟩
  let v : GaussianInt := ⟨-(a ^ 2), a⟩
  have hs : b ^ 2 = 1 + 4 * v := by
    ext <;> simp [b, v, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have hv : Odd v.re := (ha.pow.neg : Odd (-(a ^ 2)))
  obtain ⟨w, hw, he⟩ := exists_odd_re_of_pow_two_pow v hv s
  obtain ⟨u, hu, he'⟩ := exists_re_emod_two_of_pow (2 * (2 : ℤ) ^ s) w hw t
  have ht' : (t : ℤ) % 2 = 1 := by obtain ⟨j, rfl⟩ := ht; push_cast; omega
  rw [ht'] at hu
  have hbr : (b ^ (2 * (2 ^ s * t) + 1)).re =
      1 + 4 * (2 : ℤ) ^ s * (u.re - 2 * a * u.im) := by
    rw [pow_succ, pow_mul, hs, pow_mul, he]
    push_cast at he'
    rw [show 4 * (2 : GaussianInt) ^ s = 2 * (2 * 2 ^ s) by ring, he']
    have hr : ((2 : GaussianInt) ^ s).re = (2 : ℤ) ^ s := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using Zsqrtd.re_intCast (d := -1) ((2 : ℤ) ^ s)
    have hi : ((2 : GaussianInt) ^ s).im = 0 := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using Zsqrtd.im_intCast (d := -1) ((2 : ℤ) ^ s)
    simp [b, Zsqrtd.re_mul, Zsqrtd.im_mul, hr, hi]
    ring
  change (b ^ _).re = 1 ∨ (b ^ _).re = -1 at h
  rw [hbr] at h
  have hn : u.re - 2 * a * u.im ≠ 0 := by
    rw [mul_assoc]; omega
  rcases h with h | h
  · exact (mul_ne_zero (by positivity : (4 : ℤ) * 2 ^ s ≠ 0) hn) (by linarith)
  · rw [mul_assoc] at h
    omega

-- Real parts of odd powers are multiples of the real part of the base.
private theorem re_dvd_odd_pow (g : GaussianInt) (k : ℕ) : g.re ∣ (g ^ (2 * k + 1)).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq g]
    refine ⟨j * (g.re * g.re - g.im * g.im) - (g ^ (2 * k + 1)).im * (2 * g.im), ?_⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, hj]
    ring

private theorem exists_pow_eq_and_norm_eq {q z x : ℕ} (hq : Odd q) (hx : Odd x)
    (h : q ^ x = 1 + z ^ 2) : ∃ g : GaussianInt,
      g ^ x = (⟨1, (z : ℤ)⟩ : GaussianInt) ∧ g.norm = (q : ℤ) := by
  let u : GaussianInt := ⟨1, z⟩
  have hN : u.norm = (q : ℤ) ^ x := by
    have hh : (q : ℤ) ^ x = 1 + (z : ℤ) ^ 2 := by exact_mod_cast h
    rw [hh]; change 1 * 1 - -1 * (z : ℤ) * z = _; ring
  have hc : IsCoprime u (star u) := by
    apply EuclideanDomain.isCoprime_of_dvd
    · intro h0; exact one_ne_zero (congrArg Zsqrtd.re h0.1 : (1 : ℤ) = 0)
    · intro d hd _ h₁ h₂
      have hsum : u + star u = 2 := by ext <;> simp [u]
      have h₄ := Zsqrtd.natAbs_norm_dvd_of_dvd (hsum ▸ dvd_add h₁ h₂)
      change d.norm.natAbs ∣ 4 at h₄
      have hq' := Zsqrtd.natAbs_norm_dvd_of_dvd h₁
      rw [hN, Int.natAbs_pow, Int.natAbs_natCast] at hq'
      have hcop : Nat.Coprime 4 (q ^ x) := by
        simpa using ((Nat.coprime_two_left.mpr hq).pow_left 2).pow_right x
      exact hd (Zsqrtd.norm_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h₄ hq')))
  have hprod : u * star u = (q : GaussianInt) ^ x := by
    rw [← Zsqrtd.norm_eq_mul_conj, hN]; push_cast; rfl
  obtain ⟨g, e, he⟩ := exists_associated_pow_of_mul_eq_pow' hc hprod
  have he4 : (e : GaussianInt) ^ 4 = 1 := by
    rcases (GaussianInt.gaussianInt_isUnit_iff _).mp e.isUnit with hh | hh | hh | hh <;>
      rw [hh] <;> decide
  have hxx : x * x % 4 = 1 := by
    obtain ⟨a, rfl⟩ := hx
    rw [Nat.mul_mod]
    have ha : (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 := by omega
    rcases ha with ha | ha <;> rw [ha]
  have hpow : ((e : GaussianInt) ^ x) ^ x = e := by
    rw [← pow_mul, ← Nat.mod_add_div (x * x) 4, pow_add, hxx, pow_mul, he4, one_pow,
      mul_one, pow_one]
  let b := g * (e : GaussianInt) ^ x
  have hb : b ^ x = u := by simpa only [b, mul_pow, hpow] using he
  refine ⟨b, hb, ?_⟩
  have hnorm := congrArg Zsqrtd.norm hb
  rw [Zsqrtd.norm_pow, hN] at hnorm
  have hx0 : x ≠ 0 := by obtain ⟨k, hk⟩ := hx; omega
  exact (pow_left_inj₀ (GaussianInt.norm_nonneg _) (by positivity) hx0).mp hnorm

-- The norm is five modulo eight, so the even coordinate is twice an odd integer.
private theorem exists_odd_half {A : ℤ} (h : (A ^ 2) % 8 = 4) : ∃ a : ℤ, Odd a ∧ A = 2 * a := by
  have he : (A % 8) ^ 2 % 8 = 4 := by simpa [sq, Int.mul_emod] using h
  have hrem : 0 ≤ A % 8 := Int.emod_nonneg _ (by decide)
  have hlt : A % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have hh : A % 8 = 2 ∨ A % 8 = 6 := by
    generalize A % 8 = r at he hrem hlt ⊢
    interval_cases r <;> norm_num at *
  exact ⟨A / 2, ⟨A / 4, by omega⟩, by omega⟩

private theorem eq_one_of_pow_eq_one_add_sq {q x z : ℕ} (hq8 : q % 8 = 5) (hx : x ≠ 0)
    (h : q ^ x = 1 + z ^ 2) : x = 1 := by
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ho
  · have hsq : (q ^ m) ^ 2 = 1 + z ^ 2 := by simpa [pow_add, sq] using h
    have hz : z < q ^ m := by
      by_contra! hc
      have := Nat.pow_le_pow_left hc 2
      omega
    have hle : z + 1 ≤ q ^ m := by omega
    have hle' := Nat.pow_le_pow_left hle 2
    have hz0 : z = 0 := by nlinarith only [hle', hsq]
    have hgt : 1 < q ^ (m + m) := one_lt_pow₀ (by omega) hx
    simp [hz0] at h
    omega
  · have hqo : Odd q := ⟨q / 2, by omega⟩
    obtain ⟨g, hg, hnorm⟩ := exists_pow_eq_and_norm_eq hqo ho h
    obtain ⟨k, rfl⟩ := ho
    have h₁ : (g ^ (2 * k + 1)).re = 1 := congrArg Zsqrtd.re hg
    have hd := re_dvd_odd_pow g k
    rw [h₁] at hd
    have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
    have him : g.im ^ 2 % 8 = 4 := by
      have he : g.re * g.re - -1 * g.im * g.im = q := hnorm
      have hrs : g.re * g.re = 1 := by rcases hu with hr | hr <;> rw [hr] <;> decide
      rw [hrs] at he
      have hi : g.im ^ 2 = (q : ℤ) - 1 := by nlinarith only [he]
      rw [hi]; omega
    obtain ⟨a, ha, him'⟩ := exists_odd_half him
    suffices k = 0 by omega
    rcases hu with hr | hr
    · apply eq_zero_of_re_pow_eq_one_or_neg_one a ha k (Or.inl ?_)
      rwa [show (⟨1, 2 * a⟩ : GaussianInt) = g by ext <;> simp [hr, him']]
    · apply eq_zero_of_re_pow_eq_one_or_neg_one (-a) ha.neg k (Or.inr ?_)
      rw [show (⟨1, 2 * -a⟩ : GaussianInt) = -g by ext <;> simp [hr, him'],
        (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow, Zsqrtd.re_neg, h₁]

-- If 25 divides 2·5^m, then y is 10 modulo 20, so 1181 divides 3^y+1.
private theorem five_exp_eq_one {m y : ℕ} (hm : m ≠ 0) (h : 2 * 5 ^ m = 3 ^ y + 1) : m = 1 := by
  by_contra hne
  have hm' : 2 ≤ m := by omega
  have hd : 25 ∣ 2 * 5 ^ m := dvd_mul_of_dvd_right (pow_dvd_pow 5 hm') 2
  rw [h] at hd
  have hmod : (3 : ZMod 25) ^ y + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have power_period {R : Type} [Monoid R] (a : R) (ha : a ^ 20 = 1) :
      a ^ y = a ^ (y % 20) := by
    conv_lhs => rw [← Nat.mod_add_div y 20, pow_add, pow_mul, ha, one_pow, mul_one]
  rw [power_period _ (by decide)] at hmod
  have hy : y % 20 = 10 := by
    have hlt := Nat.mod_lt y (by decide : 0 < 20)
    generalize y % 20 = r at hmod hlt ⊢
    interval_cases r <;> first | rfl | exact absurd hmod (by decide)
  have hd' : 1181 ∣ 3 ^ y + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [power_period _ (by decide), hy]; decide
  rw [← h] at hd'
  have hc : Nat.Coprime 1181 (2 * 5 ^ m) :=
    (by decide : Nat.Coprime 1181 2).mul_right ((by decide : Nat.Coprime 1181 5).pow_right m)
  exact (by decide : (1181 : ℕ) ≠ 1) (hc.eq_one_of_dvd hd')

private theorem sub_eq_one_and_double_eq {p q m y z : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 2 < p) (hm : m ≠ 0) (h : (q ^ m) ^ 2 = p ^ y + z ^ 2) :
    q ^ m - z = 1 ∧ 2 * q ^ m = p ^ y + 1 := by
  let b := q ^ m
  have hb : 1 < b := one_lt_pow₀ hq.one_lt hm
  have hz : z < b := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    have ht := pow_pos hp.pos y
    change b ^ 2 = _ at h
    omega
  have hf : (b - z) * (b + z) = p ^ y := by
    rw [mul_comm, ← Nat.pow_two_sub_pow_two, show b ^ 2 = _ from h, Nat.add_sub_cancel]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hf)
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hf)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
  have hsmall : b - z = 1 := by
    by_contra hc
    have hs0 : s ≠ 0 := by rintro rfl; simp_all
    have hd := dvd_add (hs ▸ dvd_pow_self p hs0) (ht ▸ dvd_pow_self p ht0)
    rw [show b - z + (b + z) = 2 * b by omega] at hd
    rcases hp.dvd_mul.mp hd with htwo | hb'
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hp3) htwo
    · exact hne (Nat.prime_eq_prime_of_dvd_pow hp hq hb')
  rw [hsmall, one_mul] at hf
  exact ⟨hsmall, by change 2 * b = _; omega⟩

private theorem sol_eq_3_2_2_4 {p q x y z : ℕ} (hp : p.Prime) (hq : q.Prime) (hp4 : p % 4 = 3)
    (hqdef : q = 2 * p - 1) (hx : x ≠ 0) (hy : y ≠ 0) (h : q ^ x = p ^ y + z ^ 2) :
    (p, x, y, z) = (3, 2, 2, 4) := by
  have := Fact.mk hp
  have hqp : (q : ZMod p) = -1 := by
    rw [hqdef, Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, ZMod.natCast_self]; simp
  have he : Even x := (Nat.even_or_odd x).resolve_right fun ho => by
    have hm := congrArg (Nat.cast : ℕ → ZMod p) h
    simp only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, zero_pow hy, zero_add,
      hqp, ho.neg_one_pow] at hm
    exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hm.trans (pow_two _)⟩) hp4
  obtain ⟨m, rfl⟩ := he
  have hfac := sub_eq_one_and_double_eq hp hq (by omega) (by omega) (m := m) (by omega)
    (show (q ^ m) ^ 2 = _ by simpa only [pow_two, pow_add] using h)
  have hmod := congrArg (Nat.cast : ℕ → ZMod p) hfac.2
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ZMod.natCast_self, zero_pow hy, zero_add, hqp] at hmod
  have hp' : p = 3 := by
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, mul_one] at hmod
      exact False.elim (one_ne_zero (by linear_combination hmod : (1 : ZMod p) = 0))
    · rw [ho.neg_one_pow] at hmod
      have hh : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -hmod
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hh
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one
  subst p
  obtain rfl : q = 5 := hqdef
  obtain rfl : m = 1 := five_exp_eq_one (by omega) hfac.2
  obtain ⟨hs, ht⟩ := hfac
  norm_num at hs ht
  have hy' : 3 ^ y = (3 : ℕ) ^ 2 := by omega
  obtain rfl : y = 2 := (Nat.pow_right_injective (by decide : 2 ≤ 3)) hy'
  have hz : z = 4 := by omega
  simp [hz]

end prime_pair_pow_sub_pow_eq_sq_iff

/-- **Squares of the form $(2p - 1)^x - p^y$ for prime pairs.** Let $p$ be a prime with
$p \equiv 3 \pmod 4$ such that $2p - 1$ is prime. Then non-negative integers $x$, $y$ and $z$
satisfy $(2p - 1)^x - p^y = z^2$ if and only if $(x, y, z) = (0, 0, 0)$, or $p = 3$ and
$(x, y, z) = (2, 2, 4)$, or $p = 2t^2 + 1$ for some non-negative integer $t$ and
$(x, y, z) = (1, 0, 2t)$.

In the last family the two primes are $p = 2t^2 + 1$ and $2p - 1 = 4t^2 + 1$.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Theorem 4. -/
public theorem prime_pair_pow_sub_pow_eq_sq_iff {p : ℕ} (hp : p.Prime) (hq : (2 * p - 1).Prime)
    (hp4 : p % 4 = 3) (x y z : ℕ) :
    (2 * (p : ℤ) - 1) ^ x - (p : ℤ) ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (p, x, y, z) = (3, 2, 2, 4) ∨
        ∃ t : ℕ, p = 2 * t ^ 2 + 1 ∧ x = 1 ∧ y = 0 ∧ z = 2 * t := by
  constructor
  · intro hh
    let q := 2 * p - 1
    have hq' : (q : ℤ) = 2 * (p : ℤ) - 1 := by
      simp [q, Nat.cast_sub (by omega : 1 ≤ 2 * p)]
    have h : q ^ x = p ^ y + z ^ 2 := by
      zify; rw [hq']; linarith
    by_cases hx : x = 0
    · subst x
      rw [pow_zero] at h
      have hy : y = 0 := by
        by_contra hc
        have := one_lt_pow₀ hp.one_lt hc
        omega
      subst y; simp at h
      simp [h]
    by_cases hy : y = 0
    · subst y
      rw [pow_zero] at h
      have hq8 : q % 8 = 5 := by dsimp [q]; omega
      obtain rfl : x = 1 := prime_pair_pow_sub_pow_eq_sq_iff.eq_one_of_pow_eq_one_add_sq hq8 hx h
      rw [pow_one] at h
      have hsq : z ^ 2 % 4 = 0 := by omega
      have heven : z % 2 = 0 := by
        have hz : z ^ 2 % 2 = 0 := by omega
        rw [pow_two, Nat.mul_mod] at hz
        rcases Nat.mod_two_eq_zero_or_one z with he | ho
        · exact he
        · simp [ho] at hz
      let t := z / 2
      have ht : z = 2 * t := by dsimp [t]; omega
      refine Or.inr (Or.inr ⟨t, ?_, rfl, rfl, ht⟩)
      have hd : q + 1 = 2 * p := by dsimp [q]; omega
      rw [ht] at h
      nlinarith only [h, hd]
    · exact Or.inr (Or.inl (prime_pair_pow_sub_pow_eq_sq_iff.sol_eq_3_2_2_4 hp hq hp4 rfl hx hy h))
  · simp only [Prod.mk.injEq]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨t, rfl, rfl, rfl, rfl⟩)
    · norm_num
    · norm_num
    · push_cast; ring

end MetaMathlibExt
