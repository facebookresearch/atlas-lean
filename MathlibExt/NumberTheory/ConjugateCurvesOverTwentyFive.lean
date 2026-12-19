/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve WeierstrassCurve.Affine
/-- Five is prime in the quadratic-field calculations. -/
public instance frobPairFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Two is nonsquare in the prime field. -/
public instance frobPairTwoNonsquare : Fact (¬IsSquare (2:ZMod 5)) := ⟨by
  rintro ⟨u,h⟩; exact (by decide : ∀ v : ZMod 5, 2≠v*v) u h⟩
/-- The quadratic field with the chosen root of two. -/
public abbrev FrobPairField := QuadraticAlgebra (ZMod 5) 2 0
private abbrev K := FrobPairField
/-- Enumeration by the two prime-field coordinates. -/
public instance frobPairEnumeration : Fintype FrobPairField :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd 2 0).symm
/-- The chosen quadratic generator. -/
public abbrev frobPairTheta : FrobPairField := ⟨0,1⟩
private abbrev θ := frobPairTheta
/-- The curves $y^2=x^3+x+1\pm\theta$. -/
public def frobPairCurve (b : Bool) : WeierstrassCurve FrobPairField :=
  ⟨0,0,0,1,if b then 1+frobPairTheta else 1-frobPairTheta⟩
private abbrev W := frobPairCurve
/-- Both conjugate cubics have nonzero discriminant. -/
public instance frobPairElliptic (b : Bool) : (frobPairCurve b).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]; cases b <;> decide +kernel
/-- The point with abscissa $0$ on either curve. -/
public def frobPairPoint (b : Bool) : (frobPairCurve b).toAffine.Point :=
  .some 0 (if b then 2-frobPairTheta else 2+frobPairTheta)
    (equation_iff_nonsingular.mp (by rw [equation_iff]; cases b <;> decide +kernel))
private def σ : K →+* K where
  toFun x := x^5
  map_one' := one_pow 5
  map_zero' := by decide
  map_mul' x y := mul_pow x y 5
  map_add' x y := by
    have z : (2:K)+3=0 := by decide
    linear_combination (2*(x^2*y^3+x^3*y^2)+x^4*y+x*y^4)*z
private lemma sig (x : K) : σ x=x^5 := rfl
private lemma sigmaModel (b : Bool) : (W b).map σ = W (!b) := by cases b <;> ext <;> decide +kernel
private def transport {F : Type*} [Field F] [DecidableEq F] (V : WeierstrassCurve F) (f : F →+* F) :
    V.toAffine.Point →+ (V.map f).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (f x) (f y) ((V.toAffine.map_nonsingular f.injective ..).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_|⟨x,y,h⟩) (_|⟨z,w,H⟩) <;> try rfl
    by_cases e : x=z ∧ y=V.toAffine.negY z w
    · rw [Point.add_of_Y_eq e.1 e.2]; dsimp only
      rw [Point.add_of_Y_eq (congrArg f e.1) (by rw [e.2,map_negY])]; rfl
    · rw [Point.add_some e]; dsimp only
      have ne : ¬(f x=f z ∧ f y=(V.map f).toAffine.negY (f z) (f w)) := by
        rintro ⟨a,b⟩; exact e ⟨f.injective a,f.injective (b.trans (map_negY ..))⟩
      rw [Point.add_some ne]; simp only [map_slope,map_addX,map_addY]
private def change {V U : WeierstrassCurve K} (e : V = U) : V.toAffine.Point ≃+ U.toAffine.Point :=
  e ▸ AddEquiv.refl _
private def send (b : Bool) := (change (sigmaModel b)).toAddMonoidHom.comp (transport (W b) σ)
private lemma applySome (b : Bool) (x y : K) (h : (W b).toAffine.Nonsingular x y) :
    ∃ H,send b (.some x y h)=.some (x^5) (y^5) H := by
  have T : ∀ (V : WeierstrassCurve K) (e : (W b).map σ=V), ∃ H,
      change e (transport (W b) σ (.some x y h))=.some (x^5) (y^5) H := by
    rintro _ rfl; simp only [← sig]
    exact ⟨((W b).toAffine.map_nonsingular σ.injective ..).mpr h,rfl⟩
  exact T _ (sigmaModel b)
private lemma invol (b : Bool) (p : (W b).toAffine.Point) :
    change (by simp : W (!(!b))=W b) (send (!b) (send b p))=p := by
  cases b <;> cases p with
  | zero => rfl
  | some x y h =>
    obtain ⟨H,e⟩ := applySome _ _ _ h; rw [e]; obtain ⟨H',e'⟩ := applySome _ _ _ H
    rw [e']; change Point.some _ _ _=Point.some x y h; rw [Point.some.injEq]
    exact ⟨(by decide +kernel : ∀ v : K,(v^5)^5=v) x,(by decide +kernel : ∀ v : K,(v^5)^5=v) y⟩
private lemma card (b : Bool) : Nat.card (W b).toAffine.Point=32 := by
  rw [natCard_point_eq_natCard_affineSolutions_add_one]
  let S := {p : K × K // p.2^2=p.1^3+p.1+(if b then 1+θ else 1-θ)}
  let e : {p : K × K // (W b).toAffine.Equation p.1 p.2} ≃ S := Equiv.subtypeEquivRight
    (fun p ↦ by simp [equation_iff,frobPairCurve])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; cases b <;> decide +kernel
private lemma generator (b : Bool) : addOrderOf (frobPairPoint b)=32 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul
  · cases b <;> decide +kernel
  · intro q h d
    have e : q=2 := (Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp
      (h.dvd_of_dvd_pow (show q∣2^5 from d))
    subst q; cases b <;> decide +kernel
set_option maxHeartbeats 1500000 in
-- Allow the kernel to reduce the quadratic-field discriminant on both models.
private lemma jcalc (b : Bool) : (W b).j=if b then -θ else θ := by
  rw [WeierstrassCurve.j]; apply (W b).isUnit_Δ.mul_left_cancel
  have cancel : (W b).Δ * (↑((W b).Δ'⁻¹) : K) = 1 := by
    simpa only [WeierstrassCurve.coe_Δ'] using (W b).Δ'.mul_inv
  rw [← mul_assoc,cancel,one_mul]; cases b <;> decide +kernel

/-- **Nonisomorphic Frobenius-conjugate cubics with cyclic point groups of order 32.**
Over the quadratic field with 25 elements let theta square to two. The curves $y^2=x^3+x+1\pm\theta$
have opposite nonrational j-invariants, so no change of Weierstrass variables identifies them even
after extending scalars. Fifth powers on coordinates exchange the two cyclic groups of order 32 and
their generators with abscissa $0$. Both Frobenius traces are minus six; both counts include the
point at infinity.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 5, §5.3.3,
pp. 6–7, <https://math.mit.edu/classes/18.783/2017/LectureNotes5.pdf#page=7>. The lecture
explains coefficient conjugation. The two models and the arithmetic calculations are derived. -/
public theorem frobenius_conjugate_cyclic_thirty_two_curves_over_twenty_five :
    frobPairTheta^2=2 ∧ Nat.card FrobPairField=25 ∧
    (∀ b : Bool,(frobPairCurve b).Δ=(if b then frobPairTheta else -frobPairTheta) ∧
      (frobPairCurve b).j=(if b then -frobPairTheta else frobPairTheta) ∧
      Nat.card (frobPairCurve b).toAffine.Point=32 ∧ addOrderOf (frobPairPoint b)=32 ∧
      AddSubgroup.zmultiples (frobPairPoint b)=⊤ ∧ (frobPairCurve b).toAffine.frobeniusTrace= -6) ∧
    (∀ (L : Type*) [Field L] (f : FrobPairField →+* L) (C : VariableChange L),
      C • (frobPairCurve true).map f ≠ (frobPairCurve false).map f) ∧
    ∃ e : (frobPairCurve true).toAffine.Point ≃+ (frobPairCurve false).toAffine.Point,
      e (frobPairPoint true)=frobPairPoint false ∧
      (∀ x y h, ∃ h',e (.some x y h)=.some (x^5) (y^5) h') ∧
      (∀ x y h, ∃ h',e.symm (.some x y h)=.some (x^5) (y^5) h') := by
  have cK : Nat.card K=25 := by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd 2 0),Nat.card_prod,Nat.card_zmod]
  refine ⟨by decide,cK,?_,?_,?_⟩
  · intro b; refine ⟨by cases b <;> decide,jcalc b,card b,generator b,?_,?_⟩
    · apply AddSubgroup.eq_top_of_card_eq; rw [Nat.card_zmultiples,generator,card]
    · rw [frobeniusTrace_eq,cK,card]; decide
  · intro L _ f C h; have e := WeierstrassCurve.variableChange_j (W := (W true).map f) (C := C)
    have jdiff : ((W true).map f).j=((W false).map f).j := by simpa only [h] using e.symm
    rw [map_j,map_j,jcalc,jcalc] at jdiff; exact (by decide : (-θ:K)≠θ) (f.injective jdiff)
  · let e : (W true).toAffine.Point ≃+ (W false).toAffine.Point :=
      { toFun := send true, invFun := send false, left_inv := invol true, right_inv := invol false,
        map_add' := map_add _ }
    refine ⟨e,?_,applySome true,applySome false⟩
    obtain ⟨h,H⟩ := applySome true 0 (2-θ)
      (show (W true).toAffine.Nonsingular 0 (2-θ) from
        equation_iff_nonsingular.mp (by rw [equation_iff]; decide +kernel))
    change send true (Point.some 0 (2-θ) _) = Point.some 0 (2+θ) _
    rw [H,Point.some.injEq]; decide +kernel

end MetaMathlibExt
