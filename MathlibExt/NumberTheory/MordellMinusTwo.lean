/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import MathlibExt.NumberTheory.ZsqrtdNegTwoEuclidean
import MathlibExt.NumberTheory.ZsqrtdNormFactorization
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Bezout
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fermat’s integral Mordell equation with constant minus two

## References

* K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
  §3, Theorem 3.4, p. 7.
-/

namespace MetaMathlibExt

private abbrev R := Zsqrtd (-2 : ℤ)

private lemma cube_re (a : R) : (a ^ 3).re = a.re ^ 3 - 6 * a.re * a.im ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma cube_im (a : R) : (a ^ 3).im = a.im * (3 * a.re ^ 2 - 2 * a.im ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma unit_sign (u : Rˣ) : (u : R) = 1 ∨ (u : R)  = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-2 : ℤ) ≤ 0) _).mpr u.isUnit
  let a : R := u
  change a.re * a.re - (-2) * a.im * a.im = 1 at h
  have hi : a.im * a.im ≤ 0 := by nlinarith [sq_nonneg a.re]
  have hz : a.im = 0 := by by_contra hn; exact (mul_self_pos.mpr hn).not_ge hi
  have hre : (a.re - 1) * (a.re + 1) = 0 := by rw [hz] at h; nlinarith
  rcases mul_eq_zero.mp hre with h₁|h₁
  · exact Or.inl (Zsqrtd.ext (by change a.re = 1; omega) hz)
  · exact Or.inr (Zsqrtd.ext (by change a.re  = -1; omega) (by change a.im  = -0; simpa using hz))

/-- **Fermat’s Mordell equation with constant minus two.** The integer solutions to
$y^2=x^3-2$ are precisely $(3,5)$ and $(3,-5)$.

Source: K. Conrad, [*Examples of Mordell’s equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
§3, Theorem 3.4, p. 7. -/
public theorem mordell_sub_two_iff (x y : ℤ) : y ^ 2 = x ^ 3 - 2 ↔ x = 3 ∧ (y = 5 ∨ y = -5) := by
  constructor
  · intro h
    have h₈ := congrArg (Int.castRingHom (ZMod 8)) h
    have hxodd : Odd x := by
      have ht : ∀ a b : ZMod 8, b ^ 2 = a ^ 3 - 2 → a.val%2 = 1 := by decide
      have hh := ht x y (by simpa using h₈)
      have hv := ZMod.val_intCast (n := 8) x
      change ((x:ZMod 8).val : ℤ) = x % 8 at hv
      exact Int.odd_iff.mpr (by omega)
    let u : R := ⟨y,1⟩
    have hN : u.norm = x ^ 3 := by change y * y - (-2) * 1 * 1 = _; linarith
    have hc : IsCoprime u (star u) := by
      apply EuclideanDomain.isCoprime_of_dvd
      · intro hz; have h₁ := congrArg Zsqrtd.im hz.1; exact one_ne_zero (show (1 : ℤ) = 0 from h₁)
      · intro d hnu _ h₁ h₂
        have hd : u - star u = (⟨0,2⟩ : R) := by ext <;> simp [u]
        have h8 := Zsqrtd.natAbs_norm_dvd_of_dvd (hd ▸ dvd_sub h₁ h₂)
        change d.norm.natAbs ∣ 8 at h8
        have h3 := Zsqrtd.natAbs_norm_dvd_of_dvd h₁
        rw [hN,Int.natAbs_pow] at h3
        have hodd : Odd x.natAbs := Int.natAbs_odd.mpr hxodd
        have hcop : Nat.Coprime 8 (x.natAbs ^ 3) :=
          (Nat.coprime_two_left.mpr hodd).pow_left 3 |>.pow_right 3
        exact hnu (Zsqrtd.norm_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h8 h3)))
    have hp : u * star u = (x : R) ^ 3 := by rw [← Zsqrtd.norm_eq_mul_conj, hN]; push_cast; rfl
    obtain ⟨g,e,he⟩ := exists_associated_pow_of_mul_eq_pow' hc hp
    obtain ⟨v,hv⟩ : ∃ v : R, v ^ 3 = u := by
      rcases unit_sign e with he'|he' <;> rw [he'] at he
      · exact ⟨g,by simpa using he⟩
      · exact ⟨-g,by simpa [(by decide : Odd 3).neg_pow] using he⟩
    have him := congrArg Zsqrtd.im hv; rw [cube_im] at him
    change v.im * (3 * v.re ^ 2 - 2 * v.im ^ 2) = 1 at him
    have hre := congrArg Zsqrtd.re hv; rw [cube_re] at hre
    change v.re ^ 3 - 6 * v.re * v.im ^ 2 = y at hre
    have hd : v.im ∣ 1 := ⟨_,him.symm⟩
    have hi := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
    rcases hi with hi|hi <;> rw [hi] at him hre <;> norm_num at him hre
    · have hs : v.re ^ 2 = 1 := by linarith
      have hf : (v.re - 1) * (v.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with hf|hf
      · have hval : v.re = 1 := by omega
        rw [hval] at hre; norm_num at hre; subst y; norm_num at h
        exact ⟨by apply (Odd.pow_injective (by decide : Odd 3)); norm_num; linarith, by decide⟩
      · have hval : v.re = -1 := by omega
        rw [hval] at hre; norm_num at hre; subst y; norm_num at h
        exact ⟨by apply (Odd.pow_injective (by decide : Odd 3)); norm_num; linarith, by decide⟩
    · omega
  · rintro ⟨rfl,rfl|rfl⟩ <;> decide

end MetaMathlibExt
