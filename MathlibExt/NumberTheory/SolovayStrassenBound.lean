/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith

/-!
# The Euler–Jacobi subgroup in the Solovay–Strassen test

If all units passed, squaring their tests would make the exponent of the unit group divide
$n-1$. This excludes repeated prime factors. At a squarefree composite, choose a nonsquare at
one prime factor and one at the complementary factor. Its Jacobi sign is negative, but the
half-power is one at the complement, a contradiction.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
  §12.3, Exercise 12.6, p. 349, <https://shoup.net/ntb/ntb-v2.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma jac_congr {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = b) :
    jacobiSym a n = jacobiSym b n := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' ..).mp h)

private noncomputable def jacMap (n : ℕ) [NeZero n] : (ZMod n)ˣ →* ZMod n where
  toFun u := (jacobiSym u.val.val n : ℤ)
  map_one' := by
    have H : jacobiSym ((1 : ZMod n).val : ℤ) n = jacobiSym 1 n := jac_congr (by simp)
    simp only [Units.val_one, H, jacobiSym.one_left, Int.cast_one]
  map_mul' u v := by
    have H : jacobiSym ((u.val * v.val).val : ℤ) n = jacobiSym ((u.val.val : ℤ) * v.val.val) n :=
      jac_congr (by simp)
    simp only [Units.val_mul, H, jacobiSym.mul_left, Int.cast_mul]

/-- **Euler–Jacobi passing units.** For odd $n>1$, the units satisfying
$u^{(n-1)/2}=(u\mid n)\pmod n$ form a subgroup of the units modulo $n$.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§12.3, Exercise 12.6(a), p. 349, <https://shoup.net/ntb/ntb-v2.pdf>. -/
public noncomputable def eulerJacobiSubgroup (n : ℕ) [NeZero n] : Subgroup (ZMod n)ˣ :=
  ((powMonoidHom ((n - 1) / 2)).comp (Units.coeHom (ZMod n))).eqLocus (jacMap n)

/-- **Euler–Jacobi membership test.** A unit lies in the passing subgroup precisely when its
half-power agrees with the Jacobi symbol of its representative.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§12.3, Exercise 12.6(a), p. 349, <https://shoup.net/ntb/ntb-v2.pdf>. -/
public theorem mem_eulerJacobiSubgroup {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    u ∈ eulerJacobiSubgroup n ↔
      (u : ZMod n) ^ ((n - 1) / 2) = (jacobiSym u.val.val n : ℤ) := Iff.rfl

private lemma pass_all_squarefree (n : ℕ) [NeZero n] (hn : 1 < n) (ho : Odd n)
    (H : eulerJacobiSubgroup n = ⊤) : Squarefree n := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have hc : ArithmeticFunction.carmichael n ∣ n - 1 := by
    rw [ArithmeticFunction.carmichael_eq_exponent hn0, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    have he := (mem_eulerJacobiSubgroup u).mp (H ▸ Subgroup.mem_top _)
    have hh : (n - 1) / 2 * 2 = n - 1 := by obtain ⟨k, hk⟩ := ho; omega
    apply Units.ext
    change (u : ZMod n) ^ (n - 1) = 1
    rw [← hh, pow_mul, he]
    have hg : (u.val.val : ℤ).gcd n = 1 := by
      rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime u
    rcases jacobiSym.eq_one_or_neg_one hg with hh | hh <;> rw [hh] <;> norm_num
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hpn : p ∣ n := (dvd_mul_right p p).trans hd
  have hpo : p ≠ 2 := fun he ↦ ho.not_two_dvd_nat (he ▸ hpn)
  have h2 : p ^ 2 ∣ n := by simpa [sq] using hd
  have h := (ArithmeticFunction.carmichael_dvd h2).trans hc
  rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hp hpo,
    Nat.totient_prime_pow_succ hp] at h
  have hp1 : p ∣ n - 1 := (show p ∣ p ^ 1 * (p - 1) by simp).trans h
  have hh := Nat.dvd_sub hpn hp1
  rw [show n - (n - 1) = 1 by omega] at hh; exact hp.not_dvd_one hh

private lemma not_all {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hcomp : ¬n.Prime) :
    eulerJacobiSubgroup n ≠ ⊤ := by
  intro H; have hsf := pass_all_squarefree n hn ho H
  obtain ⟨p, hp, q, hnq⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hcop := Nat.coprime_of_squarefree_mul (hnq ▸ hsf)
  have hq : 1 < q := by
    have hq0 : q ≠ 0 := fun he ↦ by rw [he, mul_zero] at hnq; omega
    by_contra! hq; rw [show q = 1 by omega, mul_one] at hnq; exact hcomp (hnq ▸ hp)
  have hpn : p ∣ n := ⟨q, hnq⟩
  have hqn : q ∣ n := ⟨p, by rwa [mul_comm]⟩
  have hp2 : p ≠ 2 := fun he ↦ ho.not_two_dvd_nat (he ▸ hpn)
  have hq2 : 2 < q := by
    by_contra! hh; exact ho.not_two_dvd_nat (show 2 ∣ n by rwa [← show q = 2 by omega])
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨by omega⟩
  have : Fact (2 < q) := ⟨hq2⟩
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let k := (Nat.chineseRemainder hcop b.val 1).val
  have hk₁ : k ≡ b.val [MOD p] := (Nat.chineseRemainder hcop b.val 1).prop.1
  have hk₂ : k ≡ 1 [MOD q] := (Nat.chineseRemainder hcop b.val 1).prop.2
  have hk : k.Coprime n := by
    rw [hnq, Nat.coprime_mul_iff_right]
    refine ⟨(hp.coprime_iff_not_dvd.mpr ?_).symm, ?_⟩
    · intro h; have hh := hk₁.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
      have hzero : b.val = 0 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt b.val_lt] using hh
      exact hb (by simp [show b = 0 by simpa using hzero])
    · change k.gcd q = 1
      rw [Nat.gcd_comm k q, Nat.gcd_rec q k, (show k % q = 1 % q from hk₂),
        Nat.mod_eq_of_lt hq, Nat.gcd_one_left]
  have Hjp : jacobiSym (k : ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa only [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff ..).mpr hk₁,
      ZMod.natCast_zmod_val] using hb
  have Hjq : jacobiSym (k : ℤ) q = 1 := by
    have he : (k : ZMod q) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr hk₂
    have hh : jacobiSym (k : ℤ) q = jacobiSym 1 q := jac_congr (by simpa using he)
    simpa using hh
  have Hj : jacobiSym (k : ℤ) n = -1 := by
    rw [hnq, jacobiSym.mul_right' _ hp.ne_zero (by omega), Hjp, Hjq, mul_one]
  let u := ZMod.unitOfCoprime k hk
  have he := (mem_eulerJacobiSubgroup u).mp (H ▸ Subgroup.mem_top _)
  have hv : jacobiSym (u.val.val : ℤ) n = jacobiSym (k : ℤ) n := jac_congr (by simp [u])
  change (k : ZMod n) ^ ((n - 1) / 2) = _ at he
  rw [hv, Hj, Int.cast_neg, Int.cast_one] at he
  have hh := congrArg (ZMod.castHom hqn (ZMod q)) he
  rw [map_pow, map_natCast, map_neg, map_one, (ZMod.natCast_eq_natCast_iff ..).mpr hk₂] at hh
  exact ZMod.neg_one_ne_one (by simpa using hh.symm)

/-- **Solovay–Strassen criterion and error bound.** All units pass the Euler–Jacobi test for an
odd prime. At an odd composite the passing subgroup is proper and contains at most half of the
units, so at least half the units witness compositeness.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§12.3, Exercise 12.6(a)–(d), p. 349, <https://shoup.net/ntb/ntb-v2.pdf>. The explicit
cardinality inequality is derived here using the index of the proper subgroup. -/
public theorem solovay_strassen_bound {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) :
    (eulerJacobiSubgroup n = ⊤ ↔ n.Prime) ∧ (¬n.Prime →
      2 * Nat.card (eulerJacobiSubgroup n) ≤ n.totient) := by
  constructor
  · constructor
    · intro H; by_contra hc; exact not_all hn ho hc H
    · intro hp; have : Fact n.Prime := ⟨hp⟩
      apply top_unique; intro u _; apply (mem_eulerJacobiSubgroup u).mpr
      have he := legendreSym.eq_pow n (u.val.val : ℤ)
      rw [jacobiSym.legendreSym.to_jacobiSym] at he
      have he' : n / 2 = (n - 1) / 2 := by obtain ⟨k, hk⟩ := ho; omega
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, he'] using he.symm
  · intro hc; have : NeZero n := ⟨by omega⟩
    let S := eulerJacobiSubgroup n
    have h := S.one_lt_index_of_ne_top (not_all hn ho hc)
    have hh := S.card_mul_index
    rw [Nat.card_eq_fintype_card (α := (ZMod n)ˣ), ZMod.card_units_eq_totient] at hh
    rw [← hh, mul_comm]; exact Nat.mul_le_mul_left _ h

end MathlibExt.NumberTheory
