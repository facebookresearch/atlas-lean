/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open PadicInt
private abbrev O := ℤ_[2]
private abbrev K := ℚ_[2]
private abbrev R (n : ℕ) := PadicInt.toZModPow (p := 2) n

private lemma fourth {w : O} (h : R 4 w = 1) : ∃ x : O, x ^ 4 = w := by
  have h8 : R 3 w = 1 := by
    rw [← PadicInt.cast_toZModPow 3 4 (by decide),h]; decide
  obtain ⟨t,ht⟩ := PadicInt.isSquare_of_toZModPow_three_eq_one h8
  rw [ht,map_mul] at h
  have hh : ∀ a : ZMod 16, a*a=1 → (a.cast : ZMod 8)=1 ∨ (a.cast : ZMod 8)= -1 := by decide
  have z := hh _ h
  rw [PadicInt.cast_toZModPow 3 4 (by decide)] at z
  rcases z with z|z
  · obtain ⟨x,hx⟩ := PadicInt.isSquare_of_toZModPow_three_eq_one z
    exact ⟨x,by rw [ht,hx]; ring⟩
  · obtain ⟨x,hx⟩ := PadicInt.isSquare_of_toZModPow_three_eq_one (w := -t)
      (by rw [map_neg,z,neg_neg])
    exact ⟨x,by rw [ht]; linear_combination (x^2-t)*(-hx)⟩

private lemma smallNorm {a : O} : ‖a‖ < 1 ↔ R 1 a = 0 := by
  rw [PadicInt.norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← RingHom.mem_ker,
    PadicInt.ker_toZModPow,pow_one]
private lemma unitResidue {a : O} (ha : R 1 a ≠ 0) : IsUnit a := by
  by_contra hn; exact ha (smallNorm.mp (PadicInt.not_isUnit_iff.mp hn))

private lemma integralOfSq (z : K) (a : O) (h : z ^ 2 = (a : K)) : ‖z‖ ≤ 1 := by
  have t := congrArg norm h; rw [norm_pow] at t
  have bound : ‖(a:K)‖ ≤ 1 := a.2
  nlinarith [sq_nonneg (‖z‖-1)]

private lemma resP (p : ℕ) (h : p % 8 = 1) : (p : ZMod 16) = 1 ∨ (p : ZMod 16) = 9 := by
  have hh : p%16=1 ∨ p%16=9 := by omega
  rcases hh with hh|hh
  · left; exact ZMod.val_injective 16 hh
  · right; exact ZMod.val_injective 16 hh

private lemma integralPt (p : ℕ) (hp : p % 8 = 1) (x y : K) (e : y ^ 2 = 2 - 2 * p * x ^ 4) :
    ∃ a b : O, (a : K) = x ∧ (b : K) = y ∧ IsUnit a := by
  have odd : (p:ZMod 2)=1 := by apply ZMod.val_injective; change p%2=1; omega
  have xint : ‖x‖ ≤ 1 := by
    by_contra! large
    have hx : x≠0 := by intro h; subst x; norm_num at large
    let a : O := ⟨x⁻¹,by change ‖x⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ large.le⟩
    let z := y/x^2
    have eq : z^2=((2*a^4-2*(p:O):O):K) := by
      change (y/x^2)^2=2*(x⁻¹)^4-2*(p:K); field_simp; linear_combination e
    let b : O := ⟨z,integralOfSq z _ eq⟩
    have ha : R 1 a=0 := smallNorm.mp (by
      change ‖x⁻¹‖<1; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ large)
    have ea : b^2=2*a^4-2*(p:O) := PadicInt.coe_inj.mp eq
    have red := congrArg (R 2) ea
    simp only [map_pow,map_sub,map_mul,map_ofNat,map_natCast] at red
    have ha' : (R 2 a).cast = (0 : ZMod 2) := by
      rw [PadicInt.cast_toZModPow 1 2 (by decide)]; exact ha
    have hp' : ((p:ZMod 4).cast : ZMod 2)=1 := by simpa using odd
    exact (by decide : ∀ a b c : ZMod 4, (a.cast : ZMod 2)=0 → (c.cast : ZMod 2)=1 →
      b^2 ≠ 2*a^4-2*c) _ _ _ ha' hp' red
  let a : O := ⟨x,xint⟩
  have eb : y^2=((2-2*(p:O)*a^4:O):K) := e
  let b : O := ⟨y,integralOfSq y _ eb⟩
  refine ⟨a,b,rfl,rfl,?_⟩
  have ea : b^2=2-2*(p:O)*a^4 := PadicInt.coe_inj.mp eb
  have red := congrArg (R 2) ea; simp only [map_pow,map_sub,map_mul,map_ofNat,map_natCast] at red
  apply unitResidue; intro h
  have ha' : (R 2 a).cast = (0 : ZMod 2) := by rw [PadicInt.cast_toZModPow 1 2 (by decide)]; exact h
  exact (by decide : ∀ a b c : ZMod 4, (a.cast : ZMod 2)=0 → b^2 ≠ 2-2*c*a^4) _ _ _ ha' red

private lemma ordinate (p : ℕ) (hp : p % 8 = 1) (a b : O) (e : b ^ 2 = 2 - 2 * (p : O) * a ^ 4) :
    R 3 b = (if p % 16 = 1 then 0 else 4) := by
  have r := congrArg (R 5) e; simp only [map_pow,map_sub,map_mul,map_ofNat,map_natCast] at r
  have z : ∀ (p a b : ZMod 32), (p.cast : ZMod 8)=1 → b^2=2-2*p*a^4 →
      (b.cast : ZMod 8)=(if (p.cast : ZMod 16)=1 then 0 else 4) := by decide +kernel
  have op : (p:ZMod 8)=1 := by apply ZMod.val_injective; exact hp
  have P : (p:ZMod 16)=1 ↔ p%16=1 :=
    ⟨fun h ↦ congrArg ZMod.val h, fun h ↦ ZMod.val_injective 16 h⟩
  have zz := z (p:ZMod 32) _ _ (by simpa using op) r
  simpa only [PadicInt.cast_toZModPow 3 5 (by decide),
    ZMod.cast_natCast (by decide : 16∣32),P] using zz

private lemma liftOrd (p : ℕ) (hp : p % 8 = 1) (b : O) (h : R 3 b = (if p % 16 = 1 then 0 else 4)) :
    ∃ a : O, b ^ 2 = 2 - 2 * (p : O) * a ^ 4 := by
  let j : ℕ := if p%16=1 then 0 else 4
  have hb : R 3 (b-j)=0 := by rw [map_sub,map_natCast,h]; dsimp [j]; split <;> rfl
  have hm : b-j ∈ Ideal.span {((2:ℕ):O)^3} := by rw [← PadicInt.ker_toZModPow]; exact hb
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hm
  let t := 2*k + (if p%16=1 then 0 else 1)
  have bt : b=4*t := by dsimp [t,j] at *; split_ifs at * <;> linear_combination hk
  have pu : IsUnit (p:O) := unitResidue (by
    rw [map_natCast]; intro z; have := congrArg ZMod.val z; change p%2=0 at this; omega)
  let w := (↑pu.unit⁻¹ : O)*(1-8*t^2)
  have ew : (p:O)*w=1-8*t^2 := by
    dsimp [w]; rw [← mul_assoc,show (p:O)*(↑pu.unit⁻¹ : O)=1 from pu.unit.mul_inv,one_mul]
  have Z := congrArg (R 4) ew
  simp only [map_pow,map_sub,map_mul,map_ofNat,map_natCast,map_one,t,map_add] at Z
  have hcase := resP p hp
  have w1 : R 4 w=1 := by
    by_cases cond : p%16=1
    · have pp : (p:ZMod 16)=1 := by apply ZMod.val_injective; exact cond
      rw [ite_eq_left cond,pp,map_zero] at Z; revert Z
      generalize R 4 k=u; generalize R 4 w=v; decide +revert
    · have pp : (p:ZMod 16)=9 := hcase.resolve_left (fun e ↦ cond (congrArg ZMod.val e))
      rw [ite_eq_right cond,pp,map_one] at Z; revert Z
      generalize R 4 k=u; generalize R 4 w=v; decide +revert
  obtain ⟨x,hx⟩ := fourth w1; refine ⟨x,?_⟩; rw [bt,hx]; linear_combination 2*ew

/-- **The local fibers of the quartic descent covering at its two exceptional primes.**
For a prime $p\equiv1\pmod8$, consider $y^2=2-2px^4$. Over $\mathbb Z_p$ every abscissa has two
opposite ordinates. Over the dyadic field all abscissas are units. An ordinate occurs just in the
class zero or four modulo eight, according to the prime modulo sixteen, and then has two opposite
abscissas. The rational obstruction and the behavior at infinity are taken as known.

Source: Local existence is posed as an exercise in J. S. Milne, *Elliptic Curves*, second
edition, IV §8, pp. 146–147, <https://www.jmilne.org/math/Books/EC2.pdf#page=152>.
The descriptions of the individual fibers are derived here. -/
public theorem quartic_descent_cover_exceptional_local_fibers (p : ℕ) [Fact p.Prime]
    (hp : p % 8 = 1) :
    (∀ x : ℤ_[p], ∃ y : ℤ_[p], y ≠ 0 ∧ ∀ z : ℤ_[p],
      z ^ 2 = 2 - 2 * p * x ^ 4 ↔ z = y ∨ z = -y) ∧
    (∀ x y : ℚ_[2], y ^ 2 = 2 - 2 * p * x ^ 4 →
      ∃ a b : ℤ_[2], (a : ℚ_[2]) = x ∧ (b : ℚ_[2]) = y ∧ IsUnit a) ∧
    (∀ b : ℤ_[2], (∃ a : ℤ_[2], b ^ 2 = 2 - 2 * p * a ^ 4) ↔
      PadicInt.toZModPow 3 b = (if p % 16 = 1 then 0 else 4)) ∧
    ∀ a b z : ℤ_[2], b ^ 2 = 2 - 2 * p * a ^ 4 →
      (b ^ 2 = 2 - 2 * p * z ^ 4 ↔ z = a ∨ z = -a) := by
  refine ⟨?_,integralPt p hp,fun b ↦ ⟨fun ⟨a,h⟩ ↦ ordinate p hp a b h,liftOrd p hp b⟩,?_⟩
  · intro x; let w := 2-2*(p:ℤ_[p])*x^4
    have res : toZMod w=2 := by
      simp only [w,map_sub,map_mul,map_pow,map_ofNat,map_natCast,ZMod.natCast_self,
        mul_zero,zero_mul,sub_zero]
    have nt : p ≠ 2 := by omega
    have nz : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0; rw [ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := (Fact.out : p.Prime).two_le; omega)
    obtain ⟨y,hy⟩ := PadicInt.isSquare_of_isSquare_toZMod nt (res.trans_ne nz)
      (res.symm ▸ (ZMod.exists_sq_eq_two_iff nt).mpr (Or.inl hp))
    have sy : y^2=w := by rw [hy,pow_two]
    exact ⟨y,fun e ↦ nz (by rw [← res,hy,e]; simp), fun z ↦ by
      change z^2=w ↔ _; rw [← sy,sq_eq_sq_iff_eq_or_eq_neg]⟩
  · intro a b z ha; constructor
    · intro hz
      have p0 : (p:O) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have eq : z^4=a^4 := by
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:O) ≠ 0) p0); linear_combination hz-ha
      have sq : (z^2)^2=(a^2)^2 := by simpa [← pow_mul] using eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
      · exact sq_eq_sq_iff_eq_or_eq_neg.mp h
      · have au : IsUnit a := by
          apply unitResidue; intro aa
          have ra := congrArg (R 2) ha
          simp only [map_pow,map_mul,map_ofNat,map_natCast,map_sub] at ra
          have h2 : ((R 2 a).cast : ZMod 2)=0 := by
            rw [PadicInt.cast_toZModPow 1 2 (by decide)]; exact aa
          exact (by decide : ∀ a b c : ZMod 4, (a.cast : ZMod 2)=0 → b^2 ≠ 2-2*c*a^4) _ _ _ h2 ra
        obtain ⟨v,hv⟩ := au.exists_right_inv
        have r := congrArg (R 2) h; have s := congrArg (R 2) hv
        simp only [map_pow,map_neg,map_mul,map_one] at r s
        exact False.elim ((by decide : ∀ a v z : ZMod 4, a*v=1 → z^2 ≠ -a^2) _ _ _ s r)
    · rintro (rfl|rfl)
      · exact ha
      · simpa only [show (-a)^4=a^4 by ring] using ha

end
end MetaMathlibExt
