/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Coprime.Basic
import MathlibExt.NumberTheory.GaussianIntPrimeBasics
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Bezout
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Primitive representations of a cube by two squares

## References

* S. R. Dahmen, [*A refined modular approach to the Diophantine equation $x^2+y^{2n}=z^3$*](https://arxiv.org/abs/1002.0020),
  §1, paragraph following equation (2), p. 2 (the case $n=1$).
-/

namespace MetaMathlibExt

private lemma gaussian_cube {x y z : ℤ} (hc : IsCoprime x y) (h : x ^ 2 + y ^ 2 = z ^ 3) :
    ∃ v : GaussianInt, v ^ 3 = ⟨x,y⟩ := by
  let u : GaussianInt := ⟨x,y⟩
  have hz : Odd z := by
    by_contra ho
    have he : Even z := Int.not_odd_iff_even.mp ho
    have eq4 := congrArg (Int.castRingHom (ZMod 4)) h
    have zb : (z : ZMod 2) = 0 := he.intCast_zmod_two
    let red := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have tab : ∀ a b c : ZMod 4,
         a ^ 2 + b ^ 2 = c ^ 3 → red c = 0 → red a = 0 ∧ red b = 0 := by decide
    have H := tab x y z (by simpa using eq4) (by simpa [red] using zb)
    simp only [red,map_intCast] at H
    have hh := hc.map (Int.castRingHom (ZMod 2))
    simp [H.1,H.2] at hh
  have hnorm : u.norm = z ^ 3 := by change x * x - (-1) * y * y = _; linear_combination h
  have hcop : IsCoprime u (star u) := by
    apply EuclideanDomain.isCoprime_of_dvd
    · rintro ⟨hu,_⟩
      have hx := congrArg Zsqrtd.re hu
      have hy := congrArg Zsqrtd.im hu
      change x = 0 at hx; change y = 0 at hy
      obtain ⟨r,s,hrs⟩ := hc
      simp [hx,hy] at hrs
    · intro d hd _ h₁ h₂
      have hre : u + star u = ((2 * x : ℤ) : GaussianInt) := by ext <;> simp [u]; ring
      have him : (u - star u) * (⟨0,-1⟩ : GaussianInt) = ((2 * y : ℤ) : GaussianInt) := by
        ext <;> simp [u,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
      have hdx : d ∣ ((2 * x : ℤ) : GaussianInt) := hre ▸ dvd_add h₁ h₂
      have hdy : d ∣ ((2 * y : ℤ) : GaussianInt) := him ▸ dvd_mul_of_dvd_left (dvd_sub h₁ h₂) _
      obtain ⟨r,s,hrs⟩ := hc
      have hd₂ := dvd_add (dvd_mul_of_dvd_right hdx (r : GaussianInt))
        (dvd_mul_of_dvd_right hdy (s : GaussianInt))
      have hlin : (r : GaussianInt) * ((2 * x : ℤ) : GaussianInt) +
          s * ((2 * y : ℤ) : GaussianInt) = 2 := by
        have he := congrArg (Int.castRingHom GaussianInt) hrs
        simp only [map_add,map_mul,map_one,Int.coe_castRingHom] at he
        push_cast; linear_combination 2 * he
      rw [hlin] at hd₂
      have h4 := Zsqrtd.natAbs_norm_dvd_of_dvd hd₂
      change d.norm.natAbs ∣ 4 at h4
      have h3 := Zsqrtd.natAbs_norm_dvd_of_dvd h₁
      rw [hnorm,Int.natAbs_pow] at h3
      have hrel : Nat.Coprime 4 (z.natAbs ^ 3) :=
        ((Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr hz)).pow_left 2).pow_right 3
      exact hd (Zsqrtd.norm_eq_one_iff.mp (Nat.dvd_one.mp (hrel.gcd_eq_one ▸ Nat.dvd_gcd h4 h3)))
  have hprod : u * star u = (z : GaussianInt) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm]; push_cast; rfl
  obtain ⟨g,e,he⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have h4 : (e : GaussianInt) ^ 4 = 1 := by
    rcases (GaussianInt.gaussianInt_isUnit_iff _).mp e.isUnit with hh | hh | hh | hh
      <;> rw [hh] <;> decide
  have h9 : ((e : GaussianInt) ^ 3) ^ 3 = e := by
    rw [← pow_mul, show 3 * 3 = 4 * 2 + 1 by decide,pow_add,pow_mul,h4]; simp
  exact ⟨g * (e : GaussianInt) ^ 3,by simpa only [mul_pow,h9] using he⟩

/-- **Primitive sums of two squares equal to a cube.** For coprime integers $x,y$ and an
integer $z$, the equation $x^2+y^2=z^3$ holds if and only if there are coprime integers
$u,v$ such that $x=u(u^2-3v^2)$, $y=v(3u^2-v^2)$ and $z=u^2+v^2$.

Source: S. R. Dahmen, [*A refined modular approach to the Diophantine equation $x^2+y^{2n}=z^3$*](https://arxiv.org/abs/1002.0020),
§1, case $n=1$ immediately after (2), p. 2; the converse and the zero-coordinate cases are
derived here from the same Gaussian cube identity. -/
public theorem primitive_sq_add_sq_eq_cube_iff (x y z : ℤ) (hc : IsCoprime x y) :
    x ^ 2 + y ^ 2 = z ^ 3 ↔ ∃ u v : ℤ, IsCoprime u v ∧
      x = u * (u ^ 2 - 3 * v ^ 2) ∧ y = v * (3 * u ^ 2 - v ^ 2) ∧ z = u ^ 2 + v ^ 2 := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := gaussian_cube hc h
    have hre := congrArg Zsqrtd.re hg
    have him := congrArg Zsqrtd.im hg
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
    have hx : x = g.re * (g.re ^ 2 - 3 * g.im ^ 2) := by linear_combination -hre
    have hy : y = g.im * (3 * g.re ^ 2 - g.im ^ 2) := by linear_combination -him
    have hz : z = g.re ^ 2 + g.im ^ 2 := by
      apply (Odd.pow_injective (by decide : Odd 3))
      change z ^ 3 = (g.re ^ 2 + g.im ^ 2) ^ 3
      rw [← h,hx,hy]; ring
    refine ⟨g.re,g.im,?_,hx,hy,hz⟩
    obtain ⟨a,b,hab⟩ := hc
    refine ⟨a * (g.re ^ 2 - 3 * g.im ^ 2),b * (3 * g.re ^ 2 - g.im ^ 2),?_⟩
    rw [hx,hy] at hab; linear_combination hab
  · rintro ⟨u,v,_,rfl,rfl,rfl⟩; ring

end MetaMathlibExt
