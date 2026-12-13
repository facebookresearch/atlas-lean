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
namespace TwelveTorsion
open WeierstrassCurve WeierstrassCurve.Affine
private def W : WeierstrassCurve ℤ := ⟨43,-210,-210,0,0⟩
private abbrev R := (W⁄ℚ).Point
private abbrev red (p : ℕ) [Fact p.Prime] := (W⁄(ZMod p)).Point
@[expose] public local instance p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
@[expose] public local instance p17 : Fact (Nat.Prime 17) := ⟨by decide⟩
private lemma disc : W.Δ=11650189824000 := by decide +kernel
private lemma good11 : ¬(11:ℤ)∣W.Δ := by rw [disc]; decide
private lemma good17 : ¬(17:ℤ)∣W.Δ := by rw [disc]; decide
private lemma elliptic (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) : (W⁄(ZMod p)).IsElliptic := by
  rw [isElliptic_iff]; change IsUnit ((W.map (Int.castRingHom (ZMod p))).Δ)
  rw [map_Δ,isUnit_iff_ne_zero]; exact fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
private lemma count (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) :
    Nat.card (red p)=Fintype.card {u : ZMod p × ZMod p //
      u.2^2+43*u.1*u.2-210*u.2=u.1^3-210*u.1^2}+1 := by
  have el := elliptic p h
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro v; rw [equation_iff]
  simp only [W,baseChange_a₁,algebraMap_int_eq,eq_intCast,baseChange_a₃,baseChange_a₂,
    baseChange_a₄,baseChange_a₆,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
  constructor <;> intro e <;> linear_combination e
private lemma n11 : Nat.card (red 11)=12 := by rw [count _ good11]; decide +kernel
private lemma n17 : Nat.card (red 17)=12 := by rw [count _ good17]; decide +kernel
local instance ellipticQ : (W⁄ℚ).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by decide +kernel))
private lemma pOn : (W⁄ℚ).Nonsingular 0 0 := by
  rw [←Affine.equation_iff_nonsingular,equation_iff]; norm_num [W]
private noncomputable def P : R := Point.some 0 0 pOn
private lemma orderP : addOrderOf P=12 := by
  apply (addOrderOf_eq_iff (by decide : 0<12)).mpr; refine ⟨by decide +kernel,?_⟩
  intro n h k; interval_cases n <;> decide +kernel
private abbrev Ix := Fin 12
private noncomputable def elt (i : Ix) : R := i.val • P
private lemma kill (i : Ix) : 12 • elt i=0 := by
  change 12 • (i.val • P)=0; rw [←mul_nsmul,mul_comm,mul_nsmul,
    show 12 • P=0 by decide +kernel,nsmul_zero]
private lemma separate : Function.Injective elt := by
  intro i j; exact (by decide +kernel : ∀ i j : Ix,elt i=elt j → i=j) i j
private abbrev Tor (m : ℕ) := Submodule.torsionBy ℤ R (m:ℤ)
private noncomputable def reduction (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Tor m →+ red p := (Submodule.torsionBy ℤ (red p) (m:ℤ)).subtype.toAddMonoidHom.comp
      (W.reduceRationalTorsion p h c)
private lemma faithful (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Function.Injective (reduction p m h c) :=
  Subtype.val_injective.comp (W.reduceRationalTorsion_injective _ h c)
private lemma noEleven (x : R) (h : 11 • x = 0) : x = 0 := by
  let t : Tor 11 := ⟨x,by rw [Submodule.mem_torsionBy_iff]; exact (natCast_zsmul x 11).trans h⟩
  let f := reduction 17 11 good17 (by decide); let y := f t
  have hy : 11 • y=0 := by
    rw [show 11 • y=f (11 • t) from (map_nsmul ..).symm,
      show 11 • t=0 from Subtype.ext h,map_zero]
  have a := addOrderOf_dvd_of_nsmul_eq_zero hy; have b := addOrderOf_dvd_natCard y; rw [n17] at b
  have d : addOrderOf y=1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd a b)
  have e : y=0 := by simpa only [d,one_nsmul] using addOrderOf_nsmul_eq_zero y
  exact congrArg Subtype.val ((faithful ..) (show f t=f 0 by rw [map_zero]; exact e))
private lemma cop (x : R) (pos : IsOfFinAddOrder x) : (11:ℕ).Coprime (addOrderOf x) := by
  apply (Nat.Prime.coprime_iff_not_dvd p11.out).mpr; rintro ⟨k,eq⟩
  have n := pos.addOrderOf_pos
  have e : 11 • (k • x)=0 := by rw [←mul_nsmul,mul_comm,←eq,addOrderOf_nsmul_eq_zero]
  have dv := addOrderOf_dvd_of_nsmul_eq_zero (noEleven _ e)
  have le := Nat.le_of_dvd (by omega : 0<k) dv; omega
private lemma exhaust (x : R) (h : IsOfFinAddOrder x) : ∃ i,elt i=x := by
  let m := 12*addOrderOf x
  have c : (11:ℕ).Coprime m := (by decide : (11:ℕ).Coprime 12).mul_right (cop x h)
  let f := reduction 11 m good11 c
  let g (i : Ix) : Tor m := ⟨elt i,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (12*addOrderOf x) • elt i=0
    rw [mul_nsmul,kill,nsmul_zero]⟩
  have fi := faithful 11 m good11 c
  have gi : Function.Injective g := fun _ _ e => separate (congrArg Subtype.val e)
  have onto := (Nat.bijective_iff_injective_and_card (f:=f ∘ g)).mpr ⟨fi.comp gi,by simp [Ix,n11]⟩
  let y : Tor m := ⟨x,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (12*addOrderOf x) • x=0
    rw [mul_comm,mul_nsmul,addOrderOf_nsmul_eq_zero,nsmul_zero]⟩
  obtain ⟨i,e⟩ := onto.2 (f y); exact ⟨i,congrArg Subtype.val (fi e)⟩
private lemma minimal (E : WeierstrassCurve ℤ) (C : VariableChange ℚ)
    (h : C • W.map (Int.castRingHom ℚ) = E.map (Int.castRingHom ℚ)) :
    ∃ m : ℤ, 0 < m ∧ E.Δ = m * W.Δ := by
  let q : ℚ := (C.u⁻¹ : ℚˣ)
  have hd : (E.Δ:ℚ)=q^12*W.Δ := by
    simpa only [variableChange_Δ,map_Δ,Int.coe_castRingHom,q,W] using
      (congrArg WeierstrassCurve.Δ h).symm
  have hc : (E.c₄:ℚ)=q^4*W.c₄ := by
    simpa only [variableChange_c₄,map_c₄,Int.coe_castRingHom,q,W] using
      (congrArg WeierstrassCurve.c₄ h).symm
  have cp : IsCoprime W.Δ (W.c₄^3) := by decide +kernel
  obtain ⟨a,b,hab⟩ := cp
  have ab : (a:ℚ)*W.Δ+b*(W.c₄:ℚ)^3=1 := by exact_mod_cast hab
  let m := a*E.Δ+b*E.c₄^3
  have e : (m:ℚ)=q^12 := by dsimp [m]; push_cast; rw [hd,hc]; linear_combination q^12*ab
  have nz : q ≠ 0 := Units.ne_zero C.u⁻¹
  have hm : 0<(m:ℚ) := e ▸ (by positivity)
  exact ⟨m,by exact_mod_cast hm,by exact_mod_cast (hd.trans (congrArg (· * (W.Δ:ℚ)) e.symm))⟩



/-- Integral coordinates of the multiples of (0,0), with infinity at index zero. -/
@[expose] public def cycle : Fin 12 → Option (ℤ × ℤ) :=
  ![none,some (0,0),some (210,-8820),some (-42,252),some (30,-900),some (-210,2940),
    some (14,-196),some (-210,6300),some (30,-180),some (-42,1764),some (210,0),some (0,210)]
/-- The affine coordinates of a rational point, or infinity. -/
@[expose] public def affinePair {A : WeierstrassCurve.Affine ℚ} (X : A.Point) :
    Option (ℚ × ℚ) := match X with
  | .zero => none
  | .some x y _ => some (x,y)
private lemma coord (i : Ix) : affinePair (elt i)=(cycle i).map (fun z => ((z.1:ℚ),(z.2:ℚ))) :=
  (by decide +kernel : ∀ j : Ix, affinePair (elt j)=(cycle j).map (fun z => ((z.1:ℚ),(z.2:ℚ)))) i
/-- The five primes of multiplicative reduction, in increasing order. -/
@[expose] public def prime : Fin 5 → ℕ := ![2,3,5,7,13]
/-- The discriminant valuation at each multiplicative prime. -/
@[expose] public def exponent : Fin 5 → ℕ := ![12,6,3,4,1]
/-- A smooth reduction is either infinity or a point where a partial derivative is nonzero. -/
@[expose] public def smooth (p : ℕ) (v : Option (ℤ × ℤ)) : Prop := match v with
  | none => True
  | some (x,y) => ¬(p:ℤ)∣43*y-3*x^2+420*x ∨ ¬(p:ℤ)∣2*y+43*x-210
private lemma smoothTest (i : Fin 5) (j : Fin 12) :
    smooth (prime i) (cycle j) ↔ exponent i ∣ j.val := by
  fin_cases i <;> fin_cases j <;> dsimp [smooth,cycle,prime,exponent] <;> decide
/-- The affine node and the two slopes in its tangent cone. -/
@[expose] public def node : Fin 5 → ℕ × ℕ × ℕ × ℕ := ![(0,0,0,1),(0,0,0,2),
  (0,0,0,2),(0,0,0,6),(5,4,0,9)]
private def sing {F : Type*} [CommRing F] (x y : F) :=
  y^2+43*x*y-210*y=x^3-210*x^2 ∧ 43*y=3*x^2-420*x ∧ 2*y+43*x-210=0
private lemma nodes (i : Fin 5) : let p := prime i; let (u,v,s,t) := node i
    (∀ x y : ZMod p, sing x y ↔ x=u ∧ y=v) ∧ (s : ZMod p)≠t ∧
      (∀ k : ZMod p,k^2+43*k-3*u+210=0 ↔ k=s ∨ k=t) := by
  fin_cases i <;> dsimp [prime,node,sing] <;> decide +kernel
private abbrev Tail := ZMod 6 × ZMod 3 × ZMod 4
private abbrev Cmp := ZMod 12 × Tail
private def a6 := (ZMod.castHom (by decide : 6∣12) (ZMod 6)).toAddMonoidHom
private def a3 := (ZMod.castHom (by decide : 3∣12) (ZMod 3)).toAddMonoidHom
private def a4 := (ZMod.castHom (by decide : 4∣12) (ZMod 4)).toAddMonoidHom
private def g : ZMod 12 →+ Tail := a6.prod (a3.prod a4)
private def diagonal : ZMod 12 →+ Cmp := (AddMonoidHom.id _).prod g
private def diff : Cmp →+ Tail := (AddMonoidHom.snd _ _)-g.comp (AddMonoidHom.fst _ _)
private lemma quotientIso : Nonempty ((Cmp ⧸ diagonal.range) ≃+ Tail) := by
  have eq : diagonal.range=diff.ker := by
    ext v; obtain ⟨x,y⟩ := v; change (∃ k, (k,g k)=(x,y)) ↔ y-g x=0
    rw [sub_eq_zero]; constructor
    · rintro ⟨k,e⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; rfl
    · rintro rfl; exact ⟨_,rfl⟩
  have onto : Function.Surjective diff := fun t => ⟨(0,t),by change t-g 0=t; rw [map_zero,sub_zero]⟩
  rw [eq]; exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective diff onto⟩
end TwelveTorsion
open TwelveTorsion WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] TwelveTorsion.p11 TwelveTorsion.p17

/-- **The simultaneous component map on a rational twelve-torsion group.**
On E: y²+43xy−210y=x³−210x², P=(0,0) generates E(ℚ)ₜₒᵣₛ≅ℤ/12. Its multiples include
2P=(210,−8820), 3P=(−42,252), 4P=(30,−900), and 6P=(14,−196). Both good fibers at 11
and 17 have twelve points. The equation is minimal: Δ=2¹²·3⁶·5³·7⁴·13 and c₄=1234801.
At p=2,3,5,7,13 respectively, kP has smooth reduction exactly when 12,6,3,4,1 divides k.
All five nodes split. For the component-group interpretation use the split multiplicative
reduction theorem: the component group is cyclic of order vₚ(Δ) and the points with smooth
reduction form its kernel. With the component of P as generator, the simultaneous map is
k↦(k,k mod 6,k mod 3,k mod 4,0). Its projections are surjective; it is injective with
cokernel ℤ/6 × ℤ/3 × ℤ/4 of order 72.

Source: J. S. Milne, *Elliptic Curves* (2006),
[II, Exercise 5.12, p. 69](https://www.jmilne.org/math/Books/ectext6.pdf#page=77)
and [II, §§3–4, pp. 55–63](https://www.jmilne.org/math/Books/ectext6.pdf#page=63).
The simultaneous specialization is deduced from the curve in the exercise. -/
public theorem the_simultaneous_component_map_on_a_rational_twelve_torsion_group :
    let E : WeierstrassCurve ℤ := ⟨43,-210,-210,0,0⟩
    E.Δ=2^12*3^6*5^3*7^4*13 ∧ E.c₄=1234801 ∧
    (∀ (W' : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      C • E.map (Int.castRingHom ℚ)=W'.map (Int.castRingHom ℚ) →
      ∃ m : ℤ, 0<m ∧ W'.Δ=m*E.Δ) ∧
    (∃ h : (E⁄ℚ).Nonsingular 0 0, let P := Point.some 0 0 h
      addOrderOf P=12 ∧ (∀ x, IsOfFinAddOrder x ↔ ∃! i : Fin 12,x=i.val • P) ∧
      (∀ i : Fin 12,affinePair (i.val • P)=(cycle i).map fun z => ((z.1:ℚ),(z.2:ℚ)))) ∧
    Nat.card (E⁄(ZMod 11)).Point=12 ∧ Nat.card (E⁄(ZMod 17)).Point=12 ∧
    (∀ i j,smooth (prime i) (cycle j) ↔ exponent i∣j.val) ∧
    (∀ i,let p := prime i; let (u,v,s,t) := node i
      (∀ x y : ZMod p, y^2+43*x*y-210*y=x^3-210*x^2 ∧ 43*y=3*x^2-420*x ∧
        2*y+43*x-210=0 ↔ x=u ∧ y=v) ∧
      (s:ZMod p)≠t ∧ (∀ k : ZMod p,k^2+43*k-3*u+210=0 ↔ k=s ∨ k=t)) ∧
    ∃ f : ZMod 12 →+ ZMod 12 × ZMod 6 × ZMod 3 × ZMod 4,
      (∀ k,f k=(k,(k.val:ZMod 6),(k.val:ZMod 3),(k.val:ZMod 4))) ∧ Function.Injective f ∧
      Nonempty (((ZMod 12 × ZMod 6 × ZMod 3 × ZMod 4) ⧸ f.range) ≃+ ZMod 6 × ZMod 3 × ZMod 4) ∧
      Nat.card ((ZMod 12 × ZMod 6 × ZMod 3 × ZMod 4) ⧸ f.range)=72 := by
  refine ⟨by decide +kernel,by decide +kernel,minimal,⟨pOn,orderP,?_,?_⟩,n11,n17,smoothTest,
    nodes,diagonal,?_,fun _ _ h => congrArg Prod.fst h,quotientIso,?_⟩
  · intro x; constructor
    · intro h; obtain ⟨i,e⟩ := exhaust x h
      exact ⟨i,e.symm,fun j hj => separate (hj.symm.trans e.symm)⟩
    · rintro ⟨i,rfl,_⟩; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨12,by decide,kill i⟩
  · intro i; change affinePair (elt i)=(cycle i).map _; exact coord i
  · intro k; rfl
  · rw [Nat.card_congr quotientIso.some.toEquiv,Nat.card_eq_fintype_card]; decide

end MetaMathlibExt
