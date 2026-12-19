/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyDegree
import MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinity
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Algebra.Polynomial.Derivative
import MathlibExt.FieldTheory.FinrankAlong
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SevenPointVelu
open WeierstrassCurve WeierstrassCurve.Affine
private def W : WeierstrassCurve ℤ := ⟨1,-1,1,-3,3⟩
private abbrev R := (W⁄ℚ).Point
private abbrev red (p : ℕ) [Fact p.Prime] := (W⁄(ZMod p)).Point
@[expose] public local instance p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
@[expose] public local instance p5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma disc : W.Δ=-1664 := by decide +kernel
private lemma good3 : ¬(3:ℤ)∣W.Δ := by rw [disc]; decide
private lemma good5 : ¬(5:ℤ)∣W.Δ := by rw [disc]; decide
private lemma elliptic (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) : (W⁄(ZMod p)).IsElliptic := by
  rw [isElliptic_iff]; change IsUnit ((W.map (Int.castRingHom (ZMod p))).Δ)
  rw [map_Δ,isUnit_iff_ne_zero]; exact fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
private lemma count (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) :
    Nat.card (red p)=Fintype.card {u : ZMod p × ZMod p //
      u.2^2+u.1*u.2+u.2=u.1^3-u.1^2-3*u.1+3}+1 := by
  have el := elliptic p h
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro v; rw [equation_iff]
  simp only [W,Int.reduceNeg,baseChange_a₁,algebraMap_int_eq,eq_intCast,Int.cast_one,one_mul,
    baseChange_a₃,baseChange_a₂,Int.cast_neg,Int.cast_one,baseChange_a₄,
    Int.cast_ofNat,neg_mul,baseChange_a₆]
  constructor <;> intro e <;> linear_combination e
private lemma n3 : Nat.card (red 3)=7 := by rw [count _ good3]; decide +kernel
private lemma n5 : Nat.card (red 5)=7 := by rw [count _ good5]; decide +kernel
local instance ellipticQ : (W⁄ℚ).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by decide +kernel))
private noncomputable def Epoint (x y : ℚ) (e : y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 3 * x + 3) :
    R := by
  apply Point.some x y; apply (Affine.equation_iff_nonsingular ..).mp
  rw [equation_iff]; simp [W]; linear_combination e
private noncomputable def P := Epoint (-1) 2 (by norm_num)
private abbrev Ix := Fin 7
private noncomputable def elt (i : Ix) : R := i.val • P
private lemma kill (i : Ix) : 7 • elt i=0 := (by decide +kernel : ∀ j : Ix,7 • elt j=0) i
private lemma separate : Function.Injective elt := by
  intro i j; exact (by decide +kernel : ∀ i j : Ix,elt i=elt j → i=j) i j
private abbrev Tor (m : ℕ) := Submodule.torsionBy ℤ R (m:ℤ)
private noncomputable def reduction (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Tor m →+ red p := (Submodule.torsionBy ℤ (red p) (m:ℤ)).subtype.toAddMonoidHom.comp
      (W.reduceRationalTorsion p h c)
private lemma faithful (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (c : p.Coprime m) :
    Function.Injective (reduction p m h c) :=
  Subtype.val_injective.comp (W.reduceRationalTorsion_injective _ h c)
private lemma noThree (x : R) (h : 3 • x = 0) : x = 0 := by
  let t : Tor 3 := ⟨x,by rw [Submodule.mem_torsionBy_iff]; exact (natCast_zsmul x 3).trans h⟩
  let f := reduction 5 3 good5 (by decide); let y := f t
  have hy : 3 • y=0 := by
    rw [show 3 • y=f (3 • t) from (map_nsmul ..).symm,
      show 3 • t=0 from Subtype.ext h,map_zero]
  have a := addOrderOf_dvd_of_nsmul_eq_zero hy; have b := addOrderOf_dvd_natCard y; rw [n5] at b
  have d : addOrderOf y=1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd a b)
  have e : y=0 := by simpa only [d,one_nsmul] using addOrderOf_nsmul_eq_zero y
  exact congrArg Subtype.val ((faithful ..) (show f t=f 0 by rw [map_zero]; exact e))
private lemma cop (x : R) (pos : IsOfFinAddOrder x) : (3:ℕ).Coprime (addOrderOf x) := by
  apply (Nat.Prime.coprime_iff_not_dvd p3.out).mpr; rintro ⟨k,eq⟩
  have n := pos.addOrderOf_pos
  have e : 3 • (k • x)=0 := by rw [←mul_nsmul,mul_comm,←eq,addOrderOf_nsmul_eq_zero]
  have dv := addOrderOf_dvd_of_nsmul_eq_zero (noThree _ e)
  have le := Nat.le_of_dvd (by omega : 0<k) dv; omega
private lemma exhaust (x : R) (h : IsOfFinAddOrder x) : ∃ i,elt i=x := by
  let m := 7*addOrderOf x
  have c : (3:ℕ).Coprime m := (by decide : (3:ℕ).Coprime 7).mul_right (cop x h)
  let f := reduction 3 m good3 c
  let g (i : Ix) : Tor m := ⟨elt i,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (7*addOrderOf x) • elt i=0
    rw [mul_nsmul,kill,nsmul_zero]⟩
  have fi := faithful 3 m good3 c
  have gi : Function.Injective g := fun _ _ e => separate (congrArg Subtype.val e)
  have onto := (Nat.bijective_iff_injective_and_card (f:=f ∘ g)).mpr ⟨fi.comp gi,by simp [Ix,n3]⟩
  let y : Tor m := ⟨x,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (7*addOrderOf x) • x=0
    rw [mul_comm,mul_nsmul,addOrderOf_nsmul_eq_zero,nsmul_zero]⟩
  obtain ⟨i,e⟩ := onto.2 (f y); exact ⟨i,congrArg Subtype.val (fi e)⟩


open Polynomial
/-- Numerator of the normalized Vélu abscissa. -/
@[expose] public def numP {R : Type*} [CommRing R] (x : R) :=
  x^7-6*x^6+49*x^5-42*x^4-189*x^3+414*x^2-341*x+178
/-- Cubic whose roots are the three kernel abscissas. -/
@[expose] public def kernelP {R : Type*} [CommRing R] (x : R) := (x+1)*(x-3)*(x-1)
private def vSum {R : Type*} [CommRing R] (x : R) := 4*x^3-3*x^2-10*x+13
private def U {R : Type*} [Field R] (x : R) := numP x/(kernelP x)^2
/-- Numerator of the derivative of the normalized abscissa. -/
@[expose] public def diffP {R : Type*} [CommRing R] (x : R) :=
  x^9-9*x^8-18*x^7-18*x^6+312*x^5-1404*x^4+3874*x^3-5838*x^2+4279*x-667
private def derivU {R : Type*} [Field R] (x : R) := diffP x/(kernelP x)^3
private def V {R : Type*} [Field R] (x y : R) := (derivU x*(2*y+x+1)-U x-1)/2
private lemma velu {L : Type*} [Field L] [CharZero L] (x : L) (d : kernelP x ≠ 0) :
    U x=x+4/(x+1)+16/(x+1)^2+40/(x-3)+64/(x-3)^2-2/(x-1)+4/(x-1)^2 := by
  have h := d; simp only [kernelP,mul_ne_zero_iff] at h; rcases h with ⟨⟨a,b⟩,c⟩
  unfold U numP kernelP; field_simp; ring
private lemma squareId {R : Type*} [CommRing R] (x : R) :
    diffP x^2*vSum x = 4*(numP x)^3-3*(numP x)^2*kernelP x^2-
      850*numP x*kernelP x^4-5027*kernelP x^6 := by unfold diffP numP kernelP vSum; ring
private lemma squareE {L : Type*} [Field L] [CharZero L] (x y : L)
    (h : y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 3 * x + 3) (d : kernelP x ≠ 0) :
    (V x y)^2+U x*V x y+V x y=(U x)^3-(U x)^2-213*U x-1257 := by
  have s : (2*y+x+1)^2=vSum x := by unfold vSum; linear_combination 4*h
  have key : (derivU x*(2*y+x+1))^2=4*(U x)^3-3*(U x)^2-850*U x-5027 := by
    rw [mul_pow,s]; unfold U derivU; field_simp; linear_combination squareId x
  unfold V; linear_combination key/4
private lemma ndeg : (numP (Polynomial.X : Polynomial ℚ)).natDegree=7 := by
  unfold numP; compute_degree!
private lemma ddeg : ((kernelP (Polynomial.X : Polynomial ℚ))^2).natDegree=6 := by
  unfold kernelP; compute_degree!
private lemma coprimeND :
    IsCoprime (numP (Polynomial.X : Polynomial ℚ)) ((kernelP Polynomial.X)^2) := by
  apply IsCoprime.pow_right
  have go (r : ℚ) (h : (numP (X:ℚ[X])).eval r≠0) : IsCoprime (numP X) (X-C r) :=
    ((irreducible_X_sub_C r).coprime_iff_not_dvd.mpr (fun dv => h ((dvd_iff_isRoot).mp dv))).symm
  unfold kernelP; apply IsCoprime.mul_right
  · apply IsCoprime.mul_right
    · simpa using go (-1) (by norm_num [numP])
    · simpa only [Polynomial.C_ofNat] using go 3 (by norm_num [numP])
  · simpa using go 1 (by norm_num [numP])
private noncomputable def rat := U (RatFunc.X : RatFunc ℚ)
private lemma xdegree : rat.num.natDegree=7 ∧ rat.denom.natDegree=6 := by
  let f := numP (Polynomial.X : Polynomial ℚ); let g := (kernelP (Polynomial.X : Polynomial ℚ))^2
  have hg : g≠0 := fun h => by
    have h' : g.natDegree=6 := ddeg; rw [h,Polynomial.natDegree_zero] at h'; contradiction
  have eq : rat=algebraMap ℚ[X] (RatFunc ℚ) f/algebraMap ℚ[X] (RatFunc ℚ) g := by
    simp [f,g,rat,U,numP,kernelP,map_ofNat]
  have cross := (RatFunc.num_mul_eq_mul_denom_iff (x:=rat) hg).mpr eq
  have gd : g ∣ rat.denom := (show IsCoprime g f from coprimeND.symm).dvd_of_dvd_mul_left
    ⟨rat.num,by rw [←cross,mul_comm]⟩
  have other := (RatFunc.denom_dvd (x:=rat) hg).mpr ⟨f,eq⟩
  have hm : g.Monic := by dsimp [g,kernelP]; apply Polynomial.Monic.pow; monicity <;> decide
  have de := Polynomial.eq_of_monic_of_associated hm (RatFunc.monic_denom rat)
    (associated_of_dvd_dvd gd other)
  rw [←de] at cross; have nu := mul_right_cancel₀ hg cross
  exact ⟨nu ▸ ndeg,de ▸ ddeg⟩

section GenericQuotient
variable (F : Type*) [Field F] [CharZero F]
/-- The source model with first three coefficients 1, −1, 1. -/
@[expose] public def src : WeierstrassCurve F := ⟨1,-1,1,-3,3⟩
/-- The Vélu target with final coefficients −213 and −1257. -/
@[expose] public def dst : WeierstrassCurve F := ⟨1,-1,1,-213,-1257⟩
@[expose] public local instance elSrc : (src F).IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  norm_num [src,Δ,b₂,b₄,b₆,b₈]
@[expose] public local instance elDst : (dst F).IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  norm_num [dst,Δ,b₂,b₄,b₆,b₈]
attribute [local instance high] Affine.instDecidableEqFunctionField
private abbrev L := (src F).toAffine.FunctionField
local instance cz : CharZero (L F) :=
  charZero_of_injective_algebraMap (algebraMap F (L F)).injective
private noncomputable abbrev xg : L F := Affine.genericX (src F) F
private noncomputable abbrev yg : L F := Affine.genericY (src F) F
private noncomputable def ev : F[X] →+* L F :=
  (algebraMap (src F).toAffine.CoordinateRing (L F)).comp
    (AdjoinRoot.of (src F).toAffine.polynomial)
omit [CharZero F] in
private lemma evX : (ev F) X=(xg F) := rfl
omit [CharZero F] in
private lemma valPoly (p : F[X]) (h : p ≠ 0) :
    (src F).valuationAtInfinity ((ev F) p) = WithZero.exp (2 * (p.natDegree : ℤ)) := by
  simpa only [ev,RingHom.comp_apply,ite_eq_right h] using (src F).valuationAtInfinity_polynomial p
private lemma pole : kernelP (xg F)≠0 ∧ (src F).valuationAtInfinity (U (xg F))=WithZero.exp 2 := by
  let f := numP (X:F[X]); let g := (kernelP (X:F[X]))^2
  have hf : f.natDegree=7 := by unfold f numP; compute_degree!
  have hg : g.natDegree=6 := by unfold g kernelP; compute_degree!
  have n : f≠0 := fun h => by rw [h,Polynomial.natDegree_zero] at hf; contradiction
  have d : g≠0 := fun h => by rw [h,Polynomial.natDegree_zero] at hg; contradiction
  have ef : (ev F) f=numP (xg F) := by simp [f,numP,map_ofNat,evX]
  have eg : (ev F) g=(kernelP (xg F))^2 := by simp [g,kernelP,map_ofNat,evX]
  have vx := valPoly F f n; have vy := valPoly F g d
  rw [ef,hf] at vx
  rw [eg,hg] at vy
  have ne : kernelP (xg F)≠0 := by
    intro z; rw [z,zero_pow (by decide : 2≠0),Valuation.map_zero] at vy
    exact WithZero.exp_ne_zero vy.symm
  refine ⟨ne,?_⟩; change (src F).valuationAtInfinity (numP (xg F)/kernelP (xg F)^2)=_
  rw [Valuation.map_div,vx,vy,←WithZero.exp_sub]; norm_num
omit [CharZero F] in
private lemma srcEquation {M : Type*} [Field M] [Algebra F M] {x y : M}
    (h : ((src F)⁄M).Equation x y) : y^2+x*y+y=x^3-x^2-3*x+3 := by
  rw [Affine.equation_iff] at h
  simp only [baseChange_a₁,baseChange_a₂,baseChange_a₃,baseChange_a₄,baseChange_a₆,src,
    map_one,map_neg,map_ofNat,one_mul,neg_one_mul] at h
  linear_combination h
omit [CharZero F] in
private lemma genericEq : (yg F)^2+(xg F)*(yg F)+(yg F)=(xg F)^3-(xg F)^2-3*(xg F)+3 :=
  srcEquation F (M:=((src F)⁄F).FunctionField) (Affine.generic_equation (src F) F)
private lemma targetEq : ((dst F)⁄(L F)).Nonsingular (U (xg F)) (V (xg F) (yg F)) := by
  have el : ((dst F)⁄(L F)).IsElliptic :=
    inferInstanceAs (((dst F).map (algebraMap F (L F))).IsElliptic)
  apply (Affine.equation_iff_nonsingular ..).mp; rw [equation_iff]
  simp only [baseChange_a₁,baseChange_a₂,baseChange_a₃,baseChange_a₄,baseChange_a₆,dst,
    map_one,map_neg,map_ofNat,one_mul,neg_one_mul]
  linear_combination squareE (xg F) (yg F) (genericEq F) (pole F).1
private noncomputable def quotientMap : Isogeny (src F) (dst F) :=
  ⟨Point.some (U (xg F)) (V (xg F) (yg F)) (targetEq F),Or.inr <| by
    change 1<(src F).valuationAtInfinity (U (xg F))
    rw [(pole F).2,←WithZero.exp_zero,WithZero.exp_lt_exp]; decide⟩
private lemma coordsPhi :
    let φ := quotientMap F; let x := genericX (src F) F; let y := genericY (src F) F
    φ.point.xc=x+4/(x+1)+16/(x+1)^2+40/(x-3)+64/(x-3)^2-2/(x-1)+4/(x-1)^2 ∧
    φ.point.xc=numP x/kernelP x^2 ∧ (2*φ.point.yc+φ.point.xc+1)*kernelP x^3=diffP x*(2*y+x+1) := by
  have norm (x y : L F) (h : kernelP x ≠ 0) :
      (2*V x y+U x+1)*kernelP x^3=diffP x*(2*y+x+1) := by unfold V derivU; field_simp; ring
  exact ⟨velu (xg F) (pole F).1,rfl,norm (xg F) (yg F) (pole F).1⟩
end GenericQuotient
private lemma derivativeIdentity :
    (numP (X:ℚ[X])).derivative*(kernelP X)-2*numP X*(kernelP X).derivative=diffP X := by
  simp [numP,kernelP,diffP,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.C_ofNat]; ring
local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma ords : addOrderOf P=7 := by
  apply addOrderOf_eq_prime (by decide +kernel) (by decide +kernel)
/-- The six nonidentity multiples in cyclic order. -/
@[expose] public def posXY : Fin 6 → ℚ × ℚ := ![(-1,2),(3,-6),(1,0),(1,-2),(3,2),(-1,-2)]
private lemma on (j : Fin 6) : (W⁄ℚ).Nonsingular (posXY j).1 (posXY j).2 := by
  apply (Affine.equation_iff_nonsingular ..).mp; rw [equation_iff]
  fin_cases j <;> norm_num [posXY,W]
private lemma orbit (j : Fin 6) : (j.val+1) • P=Point.some _ _ (on j) :=
  (by decide +kernel : ∀ k : Fin 6,(k.val+1) • P=Point.some _ _ (on k)) j
private lemma roots {F : Type*} [Field F] [CharZero F] (x y : F)
    (e : y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 3 * x + 3) :
    kernelP x=0 ↔ ∃ j : Fin 6, x=((posXY j).1:F) ∧ y=((posXY j).2:F) := by
  constructor
  · simp only [kernelP,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]; rintro ((rfl|rfl)|rfl)
    · have hy : (y-2)*(y+2)=0 := by linear_combination e
      rcases mul_eq_zero.mp hy with h|h
      · exact ⟨0,by norm_num [posXY],by norm_num [posXY]; linear_combination h⟩
      · exact ⟨5,by norm_num [posXY],by norm_num [posXY]; linear_combination h⟩
    · have hy : (y+6)*(y-2)=0 := by linear_combination e
      rcases mul_eq_zero.mp hy with h|h
      · exact ⟨1,by norm_num [posXY],by norm_num [posXY]; linear_combination h⟩
      · exact ⟨4,by norm_num [posXY],by norm_num [posXY]; linear_combination h⟩
    · have hy : y*(y+2)=0 := by linear_combination e
      rcases mul_eq_zero.mp hy with h|h
      · exact ⟨2,by norm_num [posXY],by simpa [posXY] using h⟩
      · exact ⟨3,by norm_num [posXY],by norm_num [posXY]; linear_combination h⟩
  · rintro ⟨j,rfl,_⟩; fin_cases j <;> norm_num [kernelP,posXY]

open AlgebraicCurve
section DegreeSquare
variable {F : Type*} [Field F]
private noncomputable def xMap (W : WeierstrassCurve F) : RatFunc F →ₐ[F] (W⁄F).FunctionField := by
  let C := (W⁄F).CoordinateRing; let K := (W⁄F).FunctionField
  let g := IsScalarTower.toAlgHom F F[X] K
  have inj : Function.Injective g := FaithfulSMul.algebraMap_injective F[X] K
  exact IsFractionRing.liftAlgHom (K:=RatFunc F) (g:=g) inj
private lemma xMapPol (W : WeierstrassCurve F) (p : F[X]) :
    xMap W (algebraMap F[X] (RatFunc F) p)=algebraMap F[X] (W⁄F).FunctionField p := by
  unfold xMap; apply IsFractionRing.lift_algebraMap; exact FaithfulSMul.algebraMap_injective F[X] _
private lemma xMapX (W : WeierstrassCurve F) : xMap W RatFunc.X=genericX W F := by
  rw [←RatFunc.algebraMap_X,xMapPol,IsScalarTower.algebraMap_apply F[X] (W⁄F).CoordinateRing]
  rfl
private lemma xMapTwo (W : WeierstrassCurve F) : finrankAlong (xMap W)=2 := by
  let K := (W⁄F).FunctionField; let C := (W⁄F).CoordinateRing
  let alg : Algebra (RatFunc F) K := (xMap W).toRingHom.toAlgebra
  have tower : IsScalarTower F[X] (RatFunc F) K :=
    IsScalarTower.of_algebraMap_eq fun x => (xMapPol W x).symm
  change Module.finrank (RatFunc F) K=2
  rw [IsFractionRing.finrank_eq F[X] (RatFunc F) C K,
    Module.finrank_eq_card_basis (CoordinateRing.basis (W⁄F)),Fintype.card_fin]
private lemma alongRange {K G : Type*} [Field K] [Field G] [Algebra F K] [Algebra F G]
    (f : K →ₐ[F] G) : Module.finrank f.fieldRange G=finrankAlong f := by
  let alg := f.toRingHom.toAlgebra
  let i : K ≃+* f.fieldRange := RingEquiv.ofBijective
    (f.toRingHom.codRestrict f.fieldRange.toSubfield fun x => ⟨x,rfl⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),fun ⟨x,y,h⟩ => ⟨y,Subtype.ext h⟩⟩
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl G) (RingHom.ext fun _ => rfl)).symm
end DegreeSquare
section Comparison
variable (F : Type*) [Field F] [CharZero F]
attribute [local instance] elSrc elDst
private noncomputable abbrev frac := U (RatFunc.X : RatFunc F)
omit [CharZero F] in
private lemma transc (hr : (frac F).denom.natDegree = 6) : Transcendental F (frac F) := by
  apply RatFunc.transcendental_of_ne_C; rintro ⟨c,e⟩
  have d := hr; rw [e,RatFunc.denom_C,Polynomial.natDegree_one] at d; contradiction
private noncomputable def substX (hr : (frac F).denom.natDegree = 6) : RatFunc F →ₐ[F] RatFunc F :=
  (IntermediateField.adjoin F ({(frac F)}:Set (RatFunc F))).val.comp
    (RatFunc.algEquivOfTranscendental (frac F) (transc F hr)).toAlgHom
omit [CharZero F] in
private lemma subX (hr : (frac F).denom.natDegree = 6) : substX F hr RatFunc.X = (frac F) := by
  simp [substX,RatFunc.algEquivOfTranscendental_X]
omit [CharZero F] in
private lemma degSub (hn : (frac F).num.natDegree = 7) (hr : (frac F).denom.natDegree = 6) :
    finrankAlong (substX F hr) = 7 := by
  rw [←alongRange]; have r : (substX F hr).fieldRange=IntermediateField.adjoin F {(frac F)} := by
    ext x; constructor
    · rintro ⟨y,rfl⟩; exact ((RatFunc.algEquivOfTranscendental (frac F) (transc F hr)) y).property
    · intro hx
      obtain ⟨y,e⟩ := (RatFunc.algEquivOfTranscendental (frac F) (transc F hr)).surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val e⟩
  rw [r]; have eq := RatFunc.finrank_eq_max_natDegree (frac F)
  rw [eq,hn,hr]; decide
private lemma nonzero : quotientMap F≠0 := fun e =>
  Point.some_ne_zero (targetEq F) (congrArg Isogeny.point e)
private lemma mapU {K G : Type*} [Field K] [Field G] (f : K →+* G) (x : K) : f (U x)=U (f x) := by
  simp [U,numP,kernelP,map_ofNat]
private lemma degSeven (hn : (frac F).num.natDegree = 7) (hr : (frac F).denom.natDegree = 6) :
    (quotientMap F).degree = 7 := by
  let f := (quotientMap F).pullback (nonzero F)
  have commute : f.comp (xMap (dst F))=(xMap (src F)).comp (substX F hr) := by
    apply AlgHom.toRingHom_injective; apply IsFractionRing.ringHom_ext (A:=F[X]); intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
    | monomial n c =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul,map_pow]
      congr 1
      · exact (f.comp (xMap (dst F))).commutes c |>.trans
          (((xMap (src F)).comp (substX F hr)).commutes c).symm
      · congr 1; change f (xMap (dst F) (algebraMap F[X] (RatFunc F) X))=_
        rw [RatFunc.algebraMap_X,xMapX,Isogeny.pullback_genericX]
        change U (xg F)=xMap (src F) (substX F hr RatFunc.X)
        rw [subX]; change U _=(xMap (src F)).toRingHom (U RatFunc.X)
        rw [mapU]; exact congrArg U (xMapX (src F)).symm
  have h := congrArg finrankAlong commute
  rw [finrankAlong_comp,finrankAlong_comp,xMapTwo,xMapTwo,degSub F hn hr] at h
  rw [Isogeny.degree_of_ne_zero (nonzero F),alongRange]; change finrankAlong f=7; omega

end Comparison

attribute [local instance] elSrc elDst

/-- Specialization of the rational map on points, sending poles to the point at infinity. -/
public noncomputable def specialize (F : Type*) [Field F] [CharZero F] [DecidableEq F] :
    (src F).toAffine.Point → (dst F).toAffine.Point
  | .zero => 0
  | .some x y hy => if h : kernelP x=0 then 0 else Point.some (U x) (V x y) (by
      apply (Affine.equation_iff_nonsingular ..).mp; rw [equation_iff]
      have e := (Affine.equation_iff ..).mp hy.1
      simp only [src,one_mul,neg_mul] at e
      simp only [dst,one_mul,neg_mul]
      have s : y^2+x*y+y=x^3-x^2-3*x+3 := by linear_combination e
      linear_combination squareE x y s h)
private lemma fiber (F : Type*) [Field F] [CharZero F] [DecidableEq F] (x y : F)
    (h : (src F).toAffine.Nonsingular x y) :
    specialize F (.some x y h)=0 ↔ ∃ j : Fin 6,x=((posXY j).1:F) ∧ y=((posXY j).2:F) := by
  have e := (Affine.equation_iff ..).mp h.1; simp only [src,one_mul,neg_mul] at e
  rw [←roots x y (by linear_combination e)]; simp only [specialize]
  split_ifs with t
  · simp [t]
  · simp [t]
private lemma torsion (x : R) : IsOfFinAddOrder x ↔ ∃! j : Fin 7,x=j.val • P := by
  constructor
  · intro h; obtain ⟨i,e⟩ := exhaust x h; exact ⟨i,e.symm,fun j h => separate (h.symm.trans e.symm)⟩
  · rintro ⟨i,rfl,_⟩; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨7,by decide,kill i⟩
end SevenPointVelu
open SevenPointVelu WeierstrassCurve WeierstrassCurve.Affine Polynomial
attribute [local instance] SevenPointVelu.elSrc SevenPointVelu.elDst SevenPointVelu.ellipticQ
attribute [local instance high] Affine.instDecidableEqFunctionField

/-- **The seven-point kernel and its Vélu quotient at conductor twenty-six.**
On y²+xy+y=x³−x²−3x+3, the point (−1,2) generates the full rational torsion group of order
seven. Its quotient is the curve with the same first three coefficients and final coefficients
−213 and −1257. The isogeny has degree seven as a function-field extension. Its finite poles
have abscissas −1, 3 and 1; in each fiber there are exactly the two corresponding nonzero multiples.
Together with infinity these six points form the kernel. The differential is normalized:
writing X,Y for the image coordinates, 2Y+X+1 equals X′ times 2y+x+1. The Vélu sums are
42 and 198. Good reduction at 3 and 5 bounds the full source torsion without a rank assumption.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition,
[§3.8, pp. 99–100](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=39) and
[Table 1, p. 111](https://johncremona.github.io/book/fulltext/table1.pdf#page=3).
The table identifies the isogeny edge; the map, its degree and kernel are calculated here. -/
public theorem the_seven_point_kernel_and_its_velu_quotient_at_conductor_twenty_six :
    let W : WeierstrassCurve ℤ := ⟨1,-1,1,-3,3⟩
    (∃ h : (W⁄ℚ).Nonsingular (-1) 2,let P := Point.some _ _ h
      addOrderOf P=7 ∧ (∀ x : (W⁄ℚ).Point,IsOfFinAddOrder x ↔ ∃! j : Fin 7,x=j.val • P) ∧
      ∀ j : Fin 6,let (x,y) := posXY j
        ∃ h,(j.val+1) • P=(Point.some x y h : (W⁄ℚ).Point)) ∧
    (∃ φ : Isogeny (src ℚ) (dst ℚ),φ.degree=7 ∧
      let x := Affine.genericX (src ℚ) ℚ; let y := Affine.genericY (src ℚ) ℚ
      let u := φ.point.xc; let v := φ.point.yc
      u=x+4/(x+1)+16/(x+1)^2+40/(x-3)+64/(x-3)^2-2/(x-1)+4/(x-1)^2 ∧
      u=numP x/kernelP x^2 ∧ (2*v+u+1)*kernelP x^3=diffP x*(2*y+x+1)) ∧
    (derivative (numP (X:ℚ[X]))*kernelP X-2*numP X*derivative (kernelP X)=diffP X) ∧
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],specialize F 0=0 ∧
      ∀ (x y : F) (h : (src F).toAffine.Nonsingular x y),specialize F (.some x y h)=0 ↔
        ∃ j : Fin 6,x=((posXY j).1:F) ∧ y=((posXY j).2:F)) ∧
    let t (x : ℤ) := 6*x^2-3*x-5; let u (x : ℤ) := 4*x^3-3*x^2-10*x+13
    let s := fun x : ℤ => u x+x*t x
    (t (-1),t 3,t 1)=(4,40,-2) ∧ (u (-1),u 3,u 1)=(16,64,4) ∧
      t (-1)+t 3+t 1=42 ∧ s (-1)+s 3+s 1=198 ∧
      (-3:ℤ)-5*42= -213 ∧ (3:ℤ)-(-3)*42-7*198= -1257 := by
  have n : (SevenPointVelu.W⁄ℚ).Nonsingular (-1) 2 := by
    apply (Affine.equation_iff_nonsingular ..).mp; rw [equation_iff]; norm_num [SevenPointVelu.W]
  exact ⟨⟨n,ords,torsion,fun j => ⟨on j,orbit j⟩⟩,⟨quotientMap ℚ,degSeven ℚ xdegree.1 xdegree.2,
    coordsPhi ℚ⟩,derivativeIdentity,fun F _ _ _ => ⟨rfl,fiber F⟩,by decide +kernel⟩

end MetaMathlibExt
