/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four square classes over Laurent series with finite residue field of odd cardinality

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Proposition 2.23 and Exercise 2.10, p. 70.
-/

namespace MetaMathlibExt
open HahnSeries LaurentSeries
open scoped PowerSeries LaurentSeries

private lemma lift_square {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (A : k⟦X⟧) (c : k)
    (hc : c ≠ 0) (hA : PowerSeries.constantCoeff A = c ^ 2) : ∃ y : k⟦X⟧, y^2=A := by
  let J := Ideal.span ({PowerSeries.X} : Set k⟦X⟧)
  let f : Polynomial k⟦X⟧ := Polynomial.X^2-Polynomial.C A
  have he : f.eval (PowerSeries.C c) ∈ J := by
    apply Ideal.mem_span_singleton.mpr; apply PowerSeries.X_dvd_iff.mpr; simp [f,hA]
  have hd : f.derivative.eval (PowerSeries.C c)=2*PowerSeries.C c := by
    simp only [f,Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero,
      Polynomial.derivative_X_pow,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]; norm_num
  have hu : IsUnit (2*PowerSeries.C c) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [map_mul,map_ofNat,PowerSeries.constantCoeff_C]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero h2 hc))
  obtain ⟨y,hy,_⟩ := HenselianRing.is_henselian (I:=J) f
    (Polynomial.monic_X_pow_sub_C _ (by decide))
    (PowerSeries.C c) he (hd ▸ hu.map (Ideal.Quotient.mk J))
  exact ⟨y,sub_eq_zero.mp (by simpa [Polynomial.IsRoot,f] using hy)⟩

private abbrev Bits := Fin 2 × Fin 2
private noncomputable def mono {k : Type*} [Field k] (u : kˣ) (i : Bits) : (LaurentSeries k)ˣ :=
  Units.mk0 (single (i.1.val:ℤ) ((u:k)^i.2.val)) (single_ne_zero (pow_ne_zero _ u.ne_zero))
private lemma quot_eq {L : Type*} [Field L] (a b : Lˣ) :
    QuotientGroup.mk' (powMonoidHom (α:=Lˣ) 2).range a =
    QuotientGroup.mk' (powMonoidHom (α:=Lˣ) 2).range b ↔ ∃ y : L, (a:L)=(b:L)*y^2 := by
  rw [QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨v,hv⟩; refine ⟨v,?_⟩; change v^2=a/b at hv
    have H := congrArg Units.val hv
    simp only [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val] at H
    rw [H]; field_simp
  · rintro ⟨y,hy⟩; have yn : y≠0 := by rintro rfl; simp at hy
    refine ⟨Units.mk0 y yn,Units.ext ?_⟩
    simp only [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_div_eq_div_val]
    apply (eq_div_iff b.ne_zero).mpr; rw [hy]; ring

private lemma factor {k : Type*} [Field k] [Finite k] (u : kˣ)
    (hu : ¬IsSquare (u:k)) (h2 : (2 : k) ≠ 0) (x : (LaurentSeries k)ˣ) :
    ∃ i : Bits, ∃ y : LaurentSeries k, (x:LaurentSeries k)=(mono u i:LaurentSeries k)*y^2 := by
  classical
  let := Fintype.ofFinite k
  let z := (x:LaurentSeries k); let a := z.leadingCoeff
  have an : a≠0 := leadingCoeff_ne_zero.mpr x.ne_zero
  have split : ∃ j : Fin 2, IsSquare (a/(u:k)^j.val) := by
    by_cases h : IsSquare a; · exact ⟨0,by simpa using h⟩
    refine ⟨1,?_⟩; change IsSquare (a/(u:k)^1); rw [pow_one]
    apply (quadraticChar_one_iff_isSquare (div_ne_zero an u.ne_zero)).mp
    have H := congrArg (quadraticChar k) (div_mul_cancel₀ a u.ne_zero)
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hu,
      quadraticChar_neg_one_iff_not_isSquare.mpr h] at H; omega
  obtain ⟨j,c,hc⟩ := split
  let v := (u:k)^j.val; have vn : v≠0 := pow_ne_zero _ u.ne_zero
  have cn : c≠0 := by rintro rfl; apply (div_ne_zero an vn); exact hc.trans (zero_mul _)
  let A := PowerSeries.C v⁻¹*z.powerSeriesPart
  have hA : PowerSeries.constantCoeff A=c^2 := by
    change PowerSeries.constantCoeff (PowerSeries.C v⁻¹*z.powerSeriesPart)=_
    rw [map_mul,PowerSeries.constantCoeff_C]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,LaurentSeries.powerSeriesPart_coeff]
    change v⁻¹*z.coeff (z.order+0)=_; rw [add_zero,← leadingCoeff_eq]; change v⁻¹*a=_
    simpa only [div_eq_inv_mul,sq] using hc
  obtain ⟨w,hw⟩ := lift_square h2 A c cn hA
  have hw' : PowerSeries.C v*w^2=z.powerSeriesPart := by
    rw [hw]; dsimp only [A]; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ vn,map_one,one_mul]
  let i : Fin 2 := ⟨(z.order%2).toNat,by omega⟩
  have hi : (i.val:ℤ)+(z.order/2+z.order/2)=z.order := by dsimp [i]; omega
  let y : LaurentSeries k := single (z.order/2) (1:k)*(HahnSeries.ofPowerSeries ℤ k w)
  refine ⟨(i,j),y,?_⟩
  have hwL := congrArg (HahnSeries.ofPowerSeries ℤ k) hw'
  simp only [map_mul,ofPowerSeries_C,map_pow,HahnSeries.C_apply] at hwL
  change z=single (i.val:ℤ) v*(single (z.order/2) (1:k)*(ofPowerSeries ℤ k w))^2
  calc z = single z.order (1:k) * (ofPowerSeries ℤ k z.powerSeriesPart) :=
          z.single_order_mul_powerSeriesPart.symm
       _ = (single z.order (1:k)*single 0 v)*(ofPowerSeries ℤ k w)^2 := by rw [← hwL,mul_assoc]
       _ = _ := by rw [mul_pow,← mul_assoc,sq (single _ (1:k)),single_mul_single,single_mul_single,
                     single_mul_single]; simp only [one_mul,mul_one,add_zero,hi]

/-- **Four square classes in the Laurent series field over an odd finite field.**
Let $k$ be a finite field of odd cardinality, let $u$ be a nonsquare unit of $k$, and let
$T$ be the series variable. The classes of $1,u,T,uT$ are distinct and exhaust the quotient
of $k((T))^\times$ by the subgroup of squares. Its cardinality is four.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Proposition 2.23, p. 70, states the representatives and the index. The proof is posed as
Exercise 2.10 in the notes and is derived here. -/
public theorem odd_finite_laurent_squareclass_representatives (k : Type*) [Field k] [Fintype k]
    (hodd : Odd (Fintype.card k)) (u : kˣ) (hu : ¬ IsSquare (u:k)) :
    let L := LaurentSeries k
    let S := (powMonoidHom (α:=Lˣ) 2).range
    let r (i : Fin 2 × Fin 2) : Lˣ := Units.mk0 (single (i.1.val:ℤ) ((u:k)^i.2.val))
      (single_ne_zero (pow_ne_zero _ u.ne_zero))
    Function.Bijective (fun i ↦ QuotientGroup.mk' S (r i)) ∧ Nat.card (Lˣ ⧸ S)=4 := by
  classical
  let S := (powMonoidHom (α:=(LaurentSeries k)ˣ) 2).range
  let f (i : Bits) := QuotientGroup.mk' S (mono u i)
  have h2 : (2 : k) ≠ 0 := by
    intro hh
    have := FiniteField.even_card_of_char_two (CharP.ringChar_of_prime_eq_zero Nat.prime_two hh)
    have h := Nat.odd_iff.mp hodd; omega
  have bij : Function.Bijective f := by
    constructor
    · intro i j e; obtain ⟨y,hy⟩ := (quot_eq (mono u i) (mono u j)).mp e
      have yn : y≠0 := by rintro rfl; simp at hy
      change single (i.1.val:ℤ) ((u:k)^i.2.val)=single (j.1.val:ℤ) ((u:k)^j.2.val)*y^2 at hy
      rw [sq] at hy; have H := congrArg HahnSeries.order hy
      simp only [order_mul (single_ne_zero (pow_ne_zero _ u.ne_zero)) (mul_ne_zero yn yn),
        order_mul yn yn,order_single (pow_ne_zero _ u.ne_zero)] at H
      have he : i.1=j.1 := Fin.ext (by omega)
      have C := congrArg HahnSeries.leadingCoeff hy
      simp only [leadingCoeff_of_single,leadingCoeff_mul] at C
      have hyc := leadingCoeff_ne_zero.mpr yn
      have hj : i.2=j.2 := by
        by_contra h
        have nch := quadraticChar_neg_one_iff_not_isSquare.mpr hu
        have E := congrArg (quadraticChar k) C
        rw [map_mul,map_pow,map_pow,← sq,quadraticChar_sq_one' hyc,mul_one,nch] at E
        have tab : ∀ a b : Fin 2, (-1:ℤ)^a.val=(-1:ℤ)^b.val → a=b := by decide
        exact h (tab _ _ E)
      exact Prod.ext he hj
    · intro a; obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective S a
      obtain ⟨i,y,hy⟩ := factor u hu h2 x
      exact ⟨i,(quot_eq _ _).mpr ⟨y,hy⟩ |>.symm⟩
  exact ⟨bij,(Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (by simp [Bits])⟩

end MetaMathlibExt
