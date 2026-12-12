/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TwelveRationalTorsionPoints
open WeierstrassCurve WeierstrassCurve.Affine
private def W : WeierstrassCurve ℤ := ⟨1,0,1,-19,26⟩
private abbrev R := (W⁄ℚ).Point
private abbrev red (p : ℕ) [Fact p.Prime] := (W⁄(ZMod p)).Point
@[expose] public local instance p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
@[expose] public local instance p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private lemma disc : W.Δ=72900 := by decide +kernel
private lemma good7 : ¬(7:ℤ)∣W.Δ := by rw [disc]; decide
private lemma good11 : ¬(11:ℤ)∣W.Δ := by rw [disc]; decide
private lemma elliptic (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) : (W⁄(ZMod p)).IsElliptic := by
  rw [isElliptic_iff]; change IsUnit ((W.map (Int.castRingHom (ZMod p))).Δ)
  rw [map_Δ,isUnit_iff_ne_zero]; exact fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
private lemma count (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) :
    Nat.card (red p)=Fintype.card {u : ZMod p × ZMod p // u.2^2+u.1*u.2+u.2=u.1^3-19*u.1+26}+1 := by
  have el := elliptic p h
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro v; rw [equation_iff]
  simp only [W,Int.reduceNeg,baseChange_a₁,algebraMap_int_eq,eq_intCast,Int.cast_one,one_mul,
    baseChange_a₃,baseChange_a₂,Int.cast_zero,zero_mul,add_zero,baseChange_a₄,Int.cast_neg,
    Int.cast_ofNat,neg_mul,baseChange_a₆]
  constructor <;> intro e <;> linear_combination e
private lemma n7 : Nat.card (red 7)=12 := by rw [count _ good7]; decide +kernel
private lemma n11 : Nat.card (red 11)=12 := by rw [count _ good11]; decide +kernel
local instance ellipticQ : (W⁄ℚ).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by decide +kernel))
private noncomputable def Epoint (x y : ℚ) (e : y ^ 2 + x * y + y = x ^ 3 - 19 * x + 26) : R := by
  apply Point.some x y; apply (Affine.equation_iff_nonsingular ..).mp
  rw [equation_iff]; simp [W]; linear_combination e
private noncomputable def P := Epoint (-2) 8 (by norm_num)
private noncomputable def Q := Epoint (-5) 2 (by norm_num)
private lemma cycle : 6 • P=0 ∧ 2 • Q=0 ∧
    2 • P=Epoint 4 (-7) (by norm_num) ∧ 3 • P=Epoint (7/4) (-11/8) (by norm_num) ∧
    3 • P+Q=Epoint 3 (-2) (by norm_num) := by decide +kernel
private abbrev Ix := Fin 6 × Fin 2
private noncomputable def elt (i : Ix) : R := i.1.val • P+i.2.val • Q
private lemma separate : Function.Injective elt := by
  intro i j; exact (by decide +kernel : ∀ i j : Ix, elt i=elt j → i=j) i j
private lemma kill (i : Ix) : 6 • elt i=0 := by
  exact (by decide +kernel : ∀ j : Ix,6 • elt j=0) i
private abbrev Tor (m : ℕ) := Submodule.torsionBy ℤ R (m:ℤ)
private noncomputable def reduction (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Tor m →+ red p := (Submodule.torsionBy ℤ (red p) (m:ℤ)).subtype.toAddMonoidHom.comp
      (W.reduceRationalTorsion p h c)
private lemma faithful (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Function.Injective (reduction p m h c) :=
  Subtype.val_injective.comp (W.reduceRationalTorsion_injective _ h c)
private lemma noSeven (x : R) (h : 7 • x = 0) : x = 0 := by
  let t : Tor 7 := ⟨x,by rw [Submodule.mem_torsionBy_iff]; exact (natCast_zsmul x 7).trans h⟩
  let f := reduction 11 7 good11 (by decide); let y := f t
  have hy : 7 • y=0 := by
    rw [show 7 • y=f (7 • t) from (map_nsmul ..).symm,
      show 7 • t=0 from Subtype.ext h,map_zero]
  have a := addOrderOf_dvd_of_nsmul_eq_zero hy; have b := addOrderOf_dvd_natCard y; rw [n11] at b
  have d : addOrderOf y=1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd a b)
  have e : y=0 := by simpa only [d,one_nsmul] using addOrderOf_nsmul_eq_zero y
  exact congrArg Subtype.val ((faithful ..) (show f t=f 0 by rw [map_zero]; exact e))
private lemma cop (x : R) (pos : IsOfFinAddOrder x) : (7:ℕ).Coprime (addOrderOf x) := by
  apply (Nat.Prime.coprime_iff_not_dvd p7.out).mpr; rintro ⟨k,eq⟩
  have n := pos.addOrderOf_pos
  have e : 7 • (k • x)=0 := by rw [←mul_nsmul,mul_comm,←eq,addOrderOf_nsmul_eq_zero]
  have dv := addOrderOf_dvd_of_nsmul_eq_zero (noSeven _ e)
  have le := Nat.le_of_dvd (by omega : 0<k) dv; omega
private lemma exhaust (x : R) (h : IsOfFinAddOrder x) : ∃ i,elt i=x := by
  let m := 6*addOrderOf x
  have c : (7:ℕ).Coprime m := (by decide : (7:ℕ).Coprime 6).mul_right (cop x h)
  let f := reduction 7 m good7 c
  let g (i : Ix) : Tor m := ⟨elt i,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (6*addOrderOf x) • elt i=0
    rw [mul_nsmul,kill,nsmul_zero]⟩
  have fi := faithful 7 m good7 c
  have gi : Function.Injective g := fun _ _ e => separate (congrArg Subtype.val e)
  have onto := (Nat.bijective_iff_injective_and_card (f:=f ∘ g)).mpr ⟨fi.comp gi,by simp [Ix,n7]⟩
  let y : Tor m := ⟨x,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (6*addOrderOf x) • x=0
    rw [mul_comm,mul_nsmul,addOrderOf_nsmul_eq_zero,nsmul_zero]⟩
  obtain ⟨i,e⟩ := onto.2 (f y); exact ⟨i,congrArg Subtype.val (fi e)⟩

private lemma ontoRed (p : ℕ) [Fact p.Prime] (good : ¬(p:ℤ) ∣ W.Δ) (c : p.Coprime 6)
    (n : Nat.card (red p) = 12) : Function.Bijective (reduction p 6 good c) := by
  let f := reduction p 6 good c
  let g (i : Ix) : Tor 6 := ⟨elt i,(natCast_zsmul (elt i) 6).trans (kill i)⟩
  have gi : Function.Injective g := fun _ _ e => separate (congrArg Subtype.val e)
  have fi := faithful p 6 good c
  have fgi := (Nat.bijective_iff_injective_and_card (f ∘ g)).mpr ⟨fi.comp gi,by simp [Ix,n]⟩
  exact ⟨fi,Function.Surjective.of_comp fgi.2⟩
private lemma orderP : addOrderOf P=6 := by
  apply (addOrderOf_eq_iff (by decide : 0<6)).mpr; refine ⟨cycle.1,?_⟩
  intro n h k; interval_cases n <;> decide +kernel
private lemma orderQ : addOrderOf Q=2 := by
  apply addOrderOf_eq_prime cycle.2.1; decide +kernel

private lemma twoTorsion (x : R) : 2 • x=0 ↔ x=0 ∨ x=Q ∨ x=3 • P ∨ x=3 • P+Q := by
  constructor
  · intro h; obtain ⟨i,rfl⟩ := exhaust x (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,h⟩)
    exact (by decide +kernel : ∀ j : Ix,2 • elt j=0 →
      elt j=0 ∨ elt j=Q ∨ elt j=3 • P ∨ elt j=3 • P+Q) i h
  · rintro (rfl|rfl|rfl|rfl) <;> decide +kernel

end TwelveRationalTorsionPoints
open TwelveRationalTorsionPoints WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] TwelveRationalTorsionPoints.p7 TwelveRationalTorsionPoints.p11
attribute [local instance] TwelveRationalTorsionPoints.ellipticQ

/-- **All twelve rational torsion points on the second curve of conductor thirty.**
On y²+xy+y=x³−19x+26 let P=(−2,8) and Q=(−5,2). Every rational torsion point is uniquely
iP+jQ for 0≤i<6 and 0≤j<2. The three nonidentity points killed by two are (−5,2), (3,−2)
and (7/4,−11/8). The last is 3P, so searching only integral coordinates on this long equation
would omit a torsion point. The discriminant is 72900. Reduction on rational torsion gives a
bijection to the entire group over each of the fields of seven and eleven elements.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition,
[§3.3, pp. 68–72](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=8) and
[Table 1, p. 111](https://johncremona.github.io/book/fulltext/table1.pdf#page=3).
The order of the torsion subgroup occurs in the table; its generators and the two bijections
are deduced here without assuming the Mordell–Weil rank. -/
public theorem all_twelve_rational_torsion_points_on_the_second_curve_of_conductor_thirty :
    let E : WeierstrassCurve ℤ := ⟨1,0,1,-19,26⟩
    E.Δ=72900 ∧
    ∃ (hP : (E⁄ℚ).Nonsingular (-2) 8) (hQ : (E⁄ℚ).Nonsingular (-5) 2),
      let P := Point.some _ _ hP; let Q := Point.some _ _ hQ
      addOrderOf P=6 ∧ addOrderOf Q=2 ∧
      (∃ h,2 • P=(Point.some 4 (-7) h : (E⁄ℚ).Point)) ∧
      (∃ h,3 • P=(Point.some (7/4) (-11/8) h : (E⁄ℚ).Point)) ∧
      (∃ h,3 • P+Q=(Point.some 3 (-2) h : (E⁄ℚ).Point)) ∧
      (∀ x : (E⁄ℚ).Point,IsOfFinAddOrder x ↔ ∃! i : Fin 6 × Fin 2,x=i.1.val • P+i.2.val • Q) ∧
      (∀ x : (E⁄ℚ).Point,2 • x=0 ↔ x=0 ∨ x=Q ∨ x=3 • P ∨ x=3 • P+Q) ∧
      Nat.card (E⁄(ZMod 7)).Point=12 ∧ Nat.card (E⁄(ZMod 11)).Point=12 ∧
      ∃ (g : ¬(7:ℤ)∣E.Δ) (h : ¬(11:ℤ)∣E.Δ),
        Function.Bijective ((Submodule.torsionBy ℤ (E⁄(ZMod 7)).Point 6).subtype.toAddMonoidHom.comp
          (E.reduceRationalTorsion 7 g (by decide : (7:ℕ).Coprime 6))) ∧
        Function.Bijective
          ((Submodule.torsionBy ℤ (E⁄(ZMod 11)).Point 6).subtype.toAddMonoidHom.comp
          (E.reduceRationalTorsion 11 h (by decide : (11:ℕ).Coprime 6))) := by
  have make (x y : ℚ) (e : y^2+x*y+y=x^3-19*x+26) : (W⁄ℚ).Nonsingular x y := by
    apply (Affine.equation_iff_nonsingular ..).mp; rw [equation_iff]; simp [W]; linear_combination e
  refine ⟨disc,make _ _ (by norm_num),make _ _ (by norm_num),orderP,orderQ,
    ⟨_,cycle.2.2.1⟩,⟨_,cycle.2.2.2.1⟩,⟨_,cycle.2.2.2.2⟩,?_,?_,
    n7,n11,good7,good11,ontoRed 7 good7 (by decide) n7,ontoRed 11 good11 (by decide) n11⟩
  · intro x; constructor
    · intro h; obtain ⟨i,e⟩ := exhaust x h
      exact ⟨i,e.symm,fun j hj => separate (hj.symm.trans e.symm)⟩
    · rintro ⟨i,rfl,_⟩; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨6,by decide,kill i⟩
  · exact twoTorsion

end MetaMathlibExt
