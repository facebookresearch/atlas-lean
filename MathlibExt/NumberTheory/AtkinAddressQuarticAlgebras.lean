/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace MetaMathlibExt
namespace AddressAlgebras
open Polynomial
noncomputable section
/-- The modular equation for degree three as a polynomial in the proposed quotient invariant. -/
public def phi {R : Type*} [CommRing R] (j z : R) :=
  z^4-j^3*z^3+j^4+2232*(j^3*z^2+j^2*z^3)-1069956*(j^3*z+j*z^3)+36864000*(j^3+z^3)
    +2587918086*j^2*z^2+8900222976000*(j^2*z+j*z^2)+452984832000000*(j^2+z^2)
    -770845966336000000*j*z+1855425871872000000000*(j+z)
public def eqA {R : Type*} [CommRing R] (a x : R) := -9*a-30*x^2
public def eqB {R : Type*} [CommRing R] (a b x : R) := -27*b-42*a*x-70*x^3
private def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter (fun z : ZMod p×ZMod p =>
    z.2^2=z.1^3+105*z.1+78153)).card
private lemma liftEq {k : Type*} [Field k] (f g u v : k[X]) (h1 : f ∣ g.comp u) (h2 : g ∣ f.comp v)
    (h3 : f ∣ v.comp u - X) (h4 : g ∣ u.comp v - X) : ∃ e : AdjoinRoot g ≃ₐ[k] AdjoinRoot f,
    e (AdjoinRoot.root g)=AdjoinRoot.mk f u ∧ e.symm (AdjoinRoot.root f)=AdjoinRoot.mk g v := by
  have hom (a b c : k[X]) (h : a ∣ b.comp c) : ∃ e : AdjoinRoot b →ₐ[k] AdjoinRoot a,
    ∀ q : k[X],e (AdjoinRoot.mk b q)=AdjoinRoot.mk a (q.comp c) := by
    let x := AdjoinRoot.root a; have zero := AdjoinRoot.mk_eq_zero.mpr h
    have ev (q : k[X]) : aeval (AdjoinRoot.mk a c) q=AdjoinRoot.mk a (q.comp c) := by
      rw [←AdjoinRoot.aeval_eq (f:=a) (q.comp c),aeval_comp,AdjoinRoot.aeval_eq]
    let e := AdjoinRoot.liftAlgHom b (Algebra.ofId k _) (AdjoinRoot.mk a c) (show aeval
      (AdjoinRoot.mk a c) b=0 from (ev b).trans zero)
    exact ⟨e,fun q => (AdjoinRoot.liftAlgHom_mk ..).trans (ev q)⟩
  obtain ⟨F,hF⟩ := hom f g u h1; obtain ⟨G,hG⟩ := hom g f v h2
  have back (a b : k[X]) (h : a ∣ b-X) : AdjoinRoot.mk a b=AdjoinRoot.root a := by
    have e := AdjoinRoot.mk_eq_zero.mpr h; rwa [map_sub,AdjoinRoot.mk_X,sub_eq_zero] at e
  have fg : F.comp G=AlgHom.id k _ := by
    apply AdjoinRoot.algHom_ext; change F (G (AdjoinRoot.mk f X))=AdjoinRoot.root f
    rw [hG,X_comp,hF]; exact back _ _ h3
  have gf : G.comp F=AlgHom.id k _ := by
    apply AdjoinRoot.algHom_ext; change G (F (AdjoinRoot.mk g X))=AdjoinRoot.root g
    rw [hF,X_comp,hG]; exact back _ _ h4
  refine ⟨AlgEquiv.ofAlgHom F G fg gf,?_,?_⟩
  · change F (AdjoinRoot.mk g X)=_; rw [hF,X_comp]
  · change G (AdjoinRoot.mk f X)=_; rw [hG,X_comp]
private lemma quarticIrr {k : Type*} [Field k] (A B C D : k)
    (hr : ∀ z : k,z^4+A*z^3+B*z^2+C*z+D≠0)
    (hq : ∀ a b : k,(-a^3+2*a*b)+A*(a^2-b)-B*a+C≠0 ∨ -a^2*b+b^2+A*a*b-B*b+D≠0) :
    Irreducible (X^4+Polynomial.C A*X^3+Polynomial.C B*X^2+Polynomial.C C*X+Polynomial.C D) := by
  let f : k[X] := X^4+Polynomial.C A*X^3+Polynomial.C B*X^2+Polynomial.C C*X+Polynomial.C D
  have deg : f.natDegree=4 := by unfold f; compute_degree!
  have mon : f.Monic := by unfold f; monicity!
  apply (mon.irreducible_iff_lt_natDegree_lt (by intro e; rw [e,natDegree_one] at deg; omega)).mpr
  rintro q mq hqdeg dvd; rw [deg] at hqdeg; have bd := Finset.mem_Ioc.mp hqdeg
  rcases (show q.natDegree=1 ∨ q.natDegree=2 by omega) with l|l
  · rw [mq.eq_X_add_C l,show X+Polynomial.C (q.coeff 0)=X-Polynomial.C
    (-(q.coeff 0)) by simp] at dvd
    have h := dvd_iff_isRoot.mp dvd; exact hr (-(q.coeff 0)) (by simpa [IsRoot.def,f] using h)
  · let a := q.coeff 1; let b := q.coeff 0
    have eq : q=X^2+Polynomial.C a*X+Polynomial.C b := by
      have e := q.as_sum_range_C_mul_X_pow; rw [l] at e; have m := mq.coeff_natDegree; rw [l] at m
      simpa [Finset.sum_range_succ,a,b,m,add_comm,add_left_comm,add_assoc] using e
    let u := -a^3+2*a*b+A*(a^2-b)-B*a+C; let v := -a^2*b+b^2+A*a*b-B*b+D
    have e : f=q*(X^2+Polynomial.C (A-a)*X+Polynomial.C (B-b-a*(A-a)))+(Polynomial.C
      u*X+Polynomial.C v) := by
      rw [eq]; dsimp [f,u,v]; simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]; ring
    have dv : q∣Polynomial.C u*X+Polynomial.C v := by
      rw [e] at dvd; exact (dvd_add_right (dvd_mul_right ..)).mp dvd
    have rq : (Polynomial.C u*X+Polynomial.C v:k[X]).natDegree≤1 := by compute_degree!
    have zero : Polynomial.C u*X+Polynomial.C v=0 := by
      by_contra n; have := natDegree_le_of_dvd dv n; omega
    have u0 := congrArg (fun z : k[X] => z.coeff 1) zero
    have v0 := congrArg (fun z : k[X] => z.coeff 0) zero
    have u1 : u=0 := by simpa using u0
    have v1 : v=0 := by simpa using v0
    exact (hq a b).elim (fun h => h u1) (fun h => h v1)
namespace At11
public abbrev k := ZMod 11
public local instance primeField : Fact (Nat.Prime 11) := ⟨by decide⟩
public def h {R : Type*} [CommRing R] (z : R) := 10 + 3*z + 1*z^2 + 1*z^4
public def m {R : Type*} [CommRing R] (z : R) := 5 + 5*z + 4*z^2 + 1*z^4
public def u {R : Type*} [CommRing R] (z : R) := 4 + 9*z + 6*z^2 + 9*z^3
public def v {R : Type*} [CommRing R] (z : R) := 8 + 7*z + 6*z^2 + 7*z^3
private lemma fm {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (11 : R) = 0) : m (u z)=0 := by
  unfold h at hz; dsimp only [m,u]
  linear_combination (7 + 2*z + 3*z^3 + 3*z^4 + 10*z^6 + 6*z^7 + 5*z^8)*hz +
    (25 + 236*z + 895*z^2 + 2279*z^3 + 4513*z^4 + 7166*z^5 + 9259*z^6 + 10065*z^7 + 8991*z^8
      + 6537*z^9 + 3975*z^10 + 1590*z^11 + 596*z^12)*ch
private lemma fh {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (11 : R) = 0) : h (v z)=0 := by
  unfold m at hz; dsimp only [h,v]
  linear_combination (5 + 9*z + 10*z^2 + 3*z^3 + 8*z^4 + 10*z^5 + 2*z^6 + 4*z^7 + 3*z^8)*hz +
    (379 + 1309*z + 2832*z^2 + 5244*z^3 + 7465*z^4 + 8871*z^5 + 9301*z^6 + 7981*z^7 +
      5913*z^8 + 3789*z^9 + 1834*z^10 + 748*z^11 + 218*z^12)*ch
private lemma rt {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (11 : R) = 0) : v (u z)=z := by
  unfold h at hz; dsimp only [v,u]
  linear_combination (3 + 3*z^2 + 4*z^3 + 9*z^4 + 10*z^5)*hz + (50 + 319*z + 873*z^2 +
    1663*z^3 + 2538*z^4 + 2882*z^5 + 2652*z^6 + 2009*z^7 + 927*z^8 + 463*z^9)*ch
private lemma rr {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (11 : R) = 0) : u (v z)=z := by
  unfold m at hz; dsimp only [u,v]
  linear_combination (6 + 8*z + 2*z^2 + 10*z^3 + 7*z^4 + 7*z^5)*hz + (458 + 1160*z + 1982*z^2
    + 3134*z^3 + 3417*z^4 + 3145*z^5 + 2603*z^6 + 1457*z^7 + 721*z^8 + 280*z^9)*ch
private lemma velu {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch :
    (11 : R) = 0) : u z*(4*(eqA 6 z)^3+27*(eqB 6 9 z)^2)=1728*(4*(eqA 6 z)^3) := by
  unfold h at hz; dsimp only [u,eqA,eqB]
  linear_combination (1 + 6*z + 4*z^2 + 7*z^3 + 6*z^4 + 9*z^5)*hz + (99295366 + 1991556*z +
    168381101*z^2 + 3470761*z^3 + 95569418*z^4 + 1347181*z^5 + 17927653*z^6 + 322084*z^7 +
      13254*z^8 + 19881*z^9)*ch
private lemma invertDen {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch : (11 : R) = 0) :
    (4*(eqA 6 z)^3+27*(eqB 6 9 z)^2)*(1*z + 3*z^2 + 10*z^3)=1 := by
  unfold h at hz; dsimp only [eqA,eqB]
  linear_combination (1 + 5*z + 10*z^2 + 3*z^4 + 10*z^5)*hz + ((-1) + 87674*z + 563639*z^2 +
    1839065*z^3 + 3270953*z^4 + 888486*z^5 + 935767*z^6 + 337990*z^7 + 6627*z^8 + 22090*z^9)*ch
private lemma characteristic (d : k[X]) : (11:AdjoinRoot d)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of d) (by decide +kernel : (11:k)=0)
private lemma charP : (11:k[X])=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=k)) (by decide +kernel :
    (11:k)=0)
private lemma facetsh : h (X:k[X])=(10 + 3*(X:k[X]) + 1*(X:k[X])^2 + 1*(X:k[X])^4) := by
  unfold h; ring
private lemma irh0 : Irreducible (10 + 3*(X:k[X]) + 1*(X:k[X])^2 + 1*(X:k[X])^4) := by
  have k := quarticIrr (k:=k) 0 1 3 10 (by decide +kernel) (by decide +kernel)
  convert k using 1; simp only [map_ofNat,map_zero,map_one]; ring
private lemma facetsm : m (X:k[X])=(5 + 5*(X:k[X]) + 4*(X:k[X])^2 + 1*(X:k[X])^4) := by
  unfold m; ring
private lemma irm0 : Irreducible (5 + 5*(X:k[X]) + 4*(X:k[X])^2 + 1*(X:k[X])^4) := by
  have k := quarticIrr (k:=k) 0 4 5 5 (by decide +kernel) (by decide +kernel)
  convert k using 1; simp only [map_ofNat,map_zero]; ring
private lemma modEq : m (X:k[X])=phi 7 X := by
  unfold m phi
  linear_combination ((-1180727572670310214036) + (-168184580565291529917)*X +
    (-46855745598526)*X^2 + (-2680303)*X^3)*charP
private lemma divEq : 3*h (X:k[X])=3*X^4+6*6*X^2+12*9*X-6^2 := by
  unfold h; linear_combination (6 + (-9)*X + (-3)*X^2)*charP
private lemma fieldMap : ∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e
    (AdjoinRoot.root _)=u (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root
      _) := by
  let h0:=h (X:k[X]); let m0:=m (X:k[X]); let x:=AdjoinRoot.root h0; let y:=AdjoinRoot.root m0
  have hx : h x=0 := by
    have t := AdjoinRoot.mk_self (f:=h0); change (AdjoinRoot.mk h0) (h X)=0 at t
    simpa only [h,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have hy : m y=0 := by
    have t := AdjoinRoot.mk_self (f:=m0); change (AdjoinRoot.mk m0) (m X)=0 at t
    simpa only [m,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have compQ (d : k[X]) (l q : k[X]) : AdjoinRoot.mk d (l.comp q)=aeval (AdjoinRoot.mk d q) l := by
    rw [←AdjoinRoot.aeval_eq,aeval_comp,AdjoinRoot.aeval_eq]
  have hd1 : h0 ∣ m0.comp (u X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,m,u,map_ofNat] using fm x hx (characteristic _)
  have hd2 : m0 ∣ h0.comp (v X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,h,v,map_ofNat] using fh y hy (characteristic _)
  have hd3 : h0 ∣ (v X).comp (u X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [v,u,map_ofNat] using rt x hx (characteristic _)
  have hd4 : m0 ∣ (u X).comp (v X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [u,v,map_ofNat] using rr y hy (characteristic _)
  obtain ⟨e,p,q⟩ := liftEq h0 m0 (u X) (v X) hd1 hd2 hd3 hd4
  exact ⟨e,by simpa [u,map_ofNat] using p,by simpa [v,map_ofNat] using q⟩
public def result := (∀ {R : Type} [CommRing R] (z : R),h z=0 → (11:R)=0 →
    u z*(4*(eqA 6 z)^3+27*(eqB 6 9 z)^2)=1728*(4*(eqA 6 z)^3) ∧ IsUnit (4*(eqA 6 z)^3+27*(eqB
      6 9 z)^2)) ∧
    (h (X:k[X])=(10 + 3*(X:k[X]) + 1*(X:k[X])^2 + 1*(X:k[X])^4)) ∧
    (Irreducible (10 + 3*(X:k[X]) + 1*(X:k[X])^2 + 1*(X:k[X])^4)) ∧
    (m (X:k[X])=(5 + 5*(X:k[X]) + 4*(X:k[X])^2 + 1*(X:k[X])^4)) ∧
    (Irreducible (5 + 5*(X:k[X]) + 4*(X:k[X])^2 + 1*(X:k[X])^4)) ∧
    (m (X:k[X])=phi 7 X) ∧
    (3*h (X:k[X])=3*X^4+6*6*X^2+12*9*X-6^2) ∧
    (count 11=10) ∧
    ((1728*(4*(6:k)^3)/(4*6^3+27*9^2):k)=7) ∧
    (∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e (AdjoinRoot.root _)=u
      (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root _))
private lemma complete : result :=
  ⟨fun z h ch => ⟨velu z h ch,isUnit_iff_exists_inv.mpr ⟨_,invertDen z h ch⟩⟩,
    facetsh, irh0, facetsm, irm0, modEq, divEq, by decide +kernel,
      by decide +kernel, fieldMap⟩
end At11
namespace At19
public abbrev k := ZMod 19
public local instance primeField : Fact (Nat.Prime 19) := ⟨by decide⟩
public def h {R : Type*} [CommRing R] (z : R) := 11 + 5*z + 1*z^2 + 1*z^4
public def m {R : Type*} [CommRing R] (z : R) := 12 + 1*z + 10*z^2 + 2*z^3 + 1*z^4
public def u {R : Type*} [CommRing R] (z : R) := 4 + 9*z + 7*z^2 + 18*z^3
public def v {R : Type*} [CommRing R] (z : R) := 2*z + 11*z^2 + 6*z^3
private lemma fm {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (19 : R) = 0) : m (u z)=0 := by
  unfold h at hz; dsimp only [m,u]
  linear_combination (6 + 13*z + 16*z^3 + 11*z^4 + 16*z^5 + 10*z^6 + 10*z^7 + 1*z^8)*hz +
    (26 + 196*z + 710*z^2 + 1953*z^3 + 4498*z^4 + 8182*z^5 + 12993*z^6 + 17880*z^7 +
      19869*z^8 + 19715*z^9 + 16063*z^10 + 8594*z^11 + 5525*z^12)*ch
private lemma fh {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (19 : R) = 0) : h (v z)=0 := by
  unfold m at hz; dsimp only [h,v]
  linear_combination (12 + 3*z + 1*z^2 + 13*z^5 + 16*z^6 + 15*z^7 + 4*z^8)*hz + ((-7) +
    (-2)*z + (-4)*z^2 + 1*z^3 + 7*z^4 + 17*z^5 + 154*z^6 + 710*z^7 + 1720*z^8 + 2171*z^9 +
      1462*z^10 + 499*z^11 + 68*z^12)*ch
private lemma rt {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (19 : R) = 0) : v (u z)=z := by
  unfold h at hz; dsimp only [v,u]
  linear_combination (5 + 15*z + 5*z^2 + 8*z^3 + 12*z^4 + 13*z^5)*hz + (27 + 169*z + 486*z^2
    + 1132*z^3 + 2157*z^4 + 2888*z^5 + 3668*z^6 + 3597*z^7 + 2148*z^8 + 1841*z^9)*ch
private lemma rr {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (19 : R) = 0) : u (v z)=z := by
  unfold m at hz; dsimp only [u,v]
  linear_combination (13 + 13*z + 5*z^2 + 5*z^3 + 4*z^4 + 12*z^5)*hz + ((-8) + (-8)*z +
    (-4)*z^2 + 15*z^3 + 171*z^4 + 793*z^5 + 2021*z^6 + 2261*z^7 + 1124*z^8 + 204*z^9)*ch
private lemma velu {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch :
    (19 : R) = 0) : u z*(4*(eqA 10 z)^3+27*(eqB 10 6 z)^2)=1728*(4*(eqA 10 z)^3) := by
  unfold h at hz; dsimp only [u,eqA,eqB]
  linear_combination (2*z + 4*z^2 + 9*z^3 + 12*z^4 + 1*z^5)*hz + (264737808 +
    (-272110)*z + 266518458*z^2 + 266117*z^3 + 92981681*z^4 + 2266802*z^5 + 10634361*z^6 +
      594710*z^7 + 8952*z^8 + 23021*z^9)*ch
private lemma invertDen {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch : (19 : R) = 0) :
    (4*(eqA 10 z)^3+27*(eqB 10 6 z)^2)*(16 + 9*z + 5*z^2 + 2*z^3)=1 := by
  unfold h at hz; dsimp only [eqA,eqB]
  linear_combination (15 + 4*z + 17*z^2 + 12*z^3 + 14*z^4 + 17*z^5)*hz +
    ((-1858882) + 2048407*z + 2714682*z^2 + 2124985*z^3 + 1681206*z^4 + 647133*z^5 +
      246916*z^6 + 76309*z^7 + 6394*z^8 + 2557*z^9)*ch
private lemma characteristic (d : k[X]) : (19:AdjoinRoot d)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of d) (by decide +kernel : (19:k)=0)
private lemma charP : (19:k[X])=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=k)) (by decide +kernel :
    (19:k)=0)
private lemma facetsh : h (X:k[X])=(2 + 15*(X:k[X]) + 1*(X:k[X])^2)*(15 + 4*(X:k[X]) +
    1*(X:k[X])^2) := by unfold h; linear_combination ((-1) + (-12)*X + (-4)*X^2 + (-1)*X^3)*charP
private lemma irh0 : Irreducible (2 + 15*(X:k[X]) + 1*(X:k[X])^2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (2 + 15*(X:k[X]) + 1*(X:k[X])^2).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma irh1 : Irreducible (15 + 4*(X:k[X]) + 1*(X:k[X])^2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (15 + 4*(X:k[X]) + 1*(X:k[X])^2).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma facetsm : m (X:k[X])=(3 + 14*(X:k[X]) + 1*(X:k[X])^2)*(4 + 7*(X:k[X]) +
    1*(X:k[X])^2) := by unfold m; linear_combination ((-4)*X + (-5)*X^2 + (-1)*X^3)*charP
private lemma irm0 : Irreducible (3 + 14*(X:k[X]) + 1*(X:k[X])^2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (3 + 14*(X:k[X]) + 1*(X:k[X])^2).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma irm1 : Irreducible (4 + 7*(X:k[X]) + 1*(X:k[X])^2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (4 + 7*(X:k[X]) + 1*(X:k[X])^2).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma modEq : m (X:k[X])=phi 8 X := by
  unfold m phi
  linear_combination ((-781233471896006440636) + (-97329456513422876133)*X +
    (-27597486510962)*X^2 + (-1497194)*X^3)*charP
private lemma divEq : 3*h (X:k[X])=3*X^4+6*10*X^2+12*6*X-10^2 := by
  unfold h; linear_combination (7 + (-3)*X + (-3)*X^2)*charP
private lemma fieldMap : ∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e
    (AdjoinRoot.root _)=u (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root
      _) := by
  let h0:=h (X:k[X]); let m0:=m (X:k[X]); let x:=AdjoinRoot.root h0; let y:=AdjoinRoot.root m0
  have hx : h x=0 := by
    have t := AdjoinRoot.mk_self (f:=h0); change (AdjoinRoot.mk h0) (h X)=0 at t
    simpa only [h,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have hy : m y=0 := by
    have t := AdjoinRoot.mk_self (f:=m0); change (AdjoinRoot.mk m0) (m X)=0 at t
    simpa only [m,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have compQ (d : k[X]) (l q : k[X]) : AdjoinRoot.mk d (l.comp q)=aeval (AdjoinRoot.mk d q) l := by
    rw [←AdjoinRoot.aeval_eq,aeval_comp,AdjoinRoot.aeval_eq]
  have hd1 : h0 ∣ m0.comp (u X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,m,u,map_ofNat] using fm x hx (characteristic _)
  have hd2 : m0 ∣ h0.comp (v X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,h,v,map_ofNat] using fh y hy (characteristic _)
  have hd3 : h0 ∣ (v X).comp (u X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [v,u,map_ofNat] using rt x hx (characteristic _)
  have hd4 : m0 ∣ (u X).comp (v X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [u,v,map_ofNat] using rr y hy (characteristic _)
  obtain ⟨e,p,q⟩ := liftEq h0 m0 (u X) (v X) hd1 hd2 hd3 hd4
  exact ⟨e,by simpa [u,map_ofNat] using p,by simpa [v,map_ofNat] using q⟩
public def result := (∀ {R : Type} [CommRing R] (z : R),h z=0 → (19:R)=0 →
    u z*(4*(eqA 10 z)^3+27*(eqB 10 6 z)^2)=1728*(4*(eqA 10 z)^3) ∧ IsUnit
      (4*(eqA 10 z)^3+27*(eqB 10 6 z)^2)) ∧
    (h (X:k[X])=(2 + 15*(X:k[X]) + 1*(X:k[X])^2)*(15 + 4*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (Irreducible (2 + 15*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (Irreducible (15 + 4*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (m (X:k[X])=(3 + 14*(X:k[X]) + 1*(X:k[X])^2)*(4 + 7*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (Irreducible (3 + 14*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (Irreducible (4 + 7*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (m (X:k[X])=phi 8 X) ∧
    (3*h (X:k[X])=3*X^4+6*10*X^2+12*6*X-10^2) ∧
    (count 19=23) ∧
    ((1728*(4*(10:k)^3)/(4*10^3+27*6^2):k)=8) ∧
    (∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e (AdjoinRoot.root _)=u
      (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root _))
private lemma complete : result :=
  ⟨fun z h ch => ⟨velu z h ch,isUnit_iff_exists_inv.mpr ⟨_,invertDen z h ch⟩⟩,
    facetsh, irh0, irh1, facetsm, irm0, irm1, modEq, divEq,
      by decide +kernel, by decide +kernel, fieldMap⟩
end At19
namespace At29
public abbrev k := ZMod 29
public local instance primeField : Fact (Nat.Prime 29) := ⟨by decide⟩
public def h {R : Type*} [CommRing R] (z : R) := 8 + 21*z + 7*z^2 + 1*z^4
public def m {R : Type*} [CommRing R] (z : R) := 15 + 17*z + 6*z^2 + 23*z^3 + 1*z^4
public def u {R : Type*} [CommRing R] (z : R) := 6 + 5*z + 26*z^2 + 12*z^3
public def v {R : Type*} [CommRing R] (z : R) := 5 + 19*z + 7*z^2 + 12*z^3
private lemma fm {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (29 : R) = 0) : m (u z)=0 := by
  unfold h at hz; dsimp only [m,u]
  linear_combination (9 + 22*z + 24*z^2 + 26*z^3 + 22*z^4 + 17*z^5 + 18*z^6 + 28*z^7 +
    1*z^8)*hz + (225 + 580*z + 3605*z^2 + 7297*z^3 + 20608*z^4 + 31998*z^5 + 50493*z^6 +
      58265*z^7 + 51464*z^8 + 39630*z^9 + 21331*z^10 + 6196*z^11 + 715*z^12)*ch
private lemma fh {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (29 : R) = 0) : h (v z)=0 := by
  unfold m at hz; dsimp only [h,v]
  linear_combination (28 + 17*z + 16*z^2 + 21*z^3 + 20*z^5 + 27*z^6 + 18*z^7 + 1*z^8)*hz +
    (17 + 362*z + 2073*z^2 + 6369*z^3 + 12426*z^4 + 18393*z^5 + 22590*z^6 + 20294*z^7 +
      17514*z^8 + 9658*z^9 + 5973*z^10 + 1667*z^11 + 715*z^12)*ch
private lemma rt {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (29 : R) = 0) : v (u z)=z := by
  unfold h at hz; dsimp only [v,u]
  linear_combination (26 + 23*z + 13*z^2 + 18*z^3 + 21*z^4 + 1*z^5)*hz +
    (95 + 216*z + 1420*z^2 + 2610*z^3 + 6905*z^4 + 9346*z^5 + 12247*z^6 + 10963*z^7 +
      4647*z^8 + 715*z^9)*ch
private lemma rr {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (29 : R) = 0) : u (v z)=z := by
  unfold m at hz; dsimp only [u,v]
  linear_combination (12 + 12*z + 2*z^2 + 7*z^3 + 15*z^4 + 1*z^5)*hz + (69 + 750*z + 2835*z^2
    + 5193*z^3 + 6702*z^4 + 7714*z^5 + 5118*z^6 + 4114*z^7 + 1250*z^8 + 715*z^9)*ch
private lemma velu {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch :
    (29 : R) = 0) : u z*(4*(eqA 18 z)^3+27*(eqB 18 27 z)^2)=1728*(4*(eqA 18 z)^3) := by
  unfold h at hz; dsimp only [u,eqA,eqB]
  linear_combination (13 + 26*z + 13*z^2 + 9*z^3 + 6*z^4 + 5*z^5)*hz +
    (1012779938 + 5699230*z + 566947749*z^2 + 27184241*z^3 + 122635787*z^4 + 5137581*z^5 +
      8574040*z^6 + 462704*z^7 + 21786*z^8 + 10055*z^9)*ch
private lemma invertDen {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch : (29 : R) = 0) :
    (4*(eqA 18 z)^3+27*(eqB 18 27 z)^2)*(9 + 7*z + 28*z^2 + 1*z^3)=1 := by
  unfold h at hz; dsimp only [eqA,eqB]
  linear_combination (15 + 25*z + 2*z^2 + 19*z^3 + 2*z^4 + 27*z^5)*hz +
    ((-824654) + 8594666*z + 6475006*z^2 + 30942342*z^3 + 7812552*z^4 + 3134384*z^5 +
      1172413*z^6 + 44068*z^7 + 23462*z^8 + 837*z^9)*ch
private lemma characteristic (d : k[X]) : (29:AdjoinRoot d)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of d) (by decide +kernel : (29:k)=0)
private lemma charP : (29:k[X])=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=k)) (by decide +kernel :
    (29:k)=0)
private lemma facetsh : h (X:k[X])=(10 + 1*(X:k[X]))*(23 + 1*(X:k[X]))*(25 + 25*(X:k[X]) +
    1*(X:k[X])^2) := by
      unfold h; linear_combination ((-198) + (-226)*X + (-37)*X^2 + (-2)*X^3)*charP
private lemma irh0 : Irreducible (10 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irh1 : Irreducible (23 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irh2 : Irreducible (25 + 25*(X:k[X]) + 1*(X:k[X])^2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (25 + 25*(X:k[X]) + 1*(X:k[X])^2).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma facetsm : m (X:k[X])=(3 + 1*(X:k[X]))*(19 + 1*(X:k[X]))*(14 + 1*(X:k[X]) +
    1*(X:k[X])^2) := by unfold m; linear_combination ((-27) + (-12)*X + (-3)*X^2)*charP
private lemma irm0 : Irreducible (3 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irm1 : Irreducible (19 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irm2 : Irreducible (14 + 1*(X:k[X]) + 1*(X:k[X])^2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (14 + 1*(X:k[X]) + 1*(X:k[X])^2).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma modEq : m (X:k[X])=phi 22 X := by
  unfold m phi
  linear_combination ((-1407572014697766072629) + (-63395571321004672155)*X +
    (-22415252192826)*X^2 + (-496365)*X^3)*charP
private lemma divEq : 3*h (X:k[X])=3*X^4+6*18*X^2+12*27*X-18^2 := by
  unfold h; linear_combination (12 + (-9)*X + (-3)*X^2)*charP
private lemma fieldMap : ∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e
    (AdjoinRoot.root _)=u (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root
      _) := by
  let h0:=h (X:k[X]); let m0:=m (X:k[X]); let x:=AdjoinRoot.root h0; let y:=AdjoinRoot.root m0
  have hx : h x=0 := by
    have t := AdjoinRoot.mk_self (f:=h0); change (AdjoinRoot.mk h0) (h X)=0 at t
    simpa only [h,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have hy : m y=0 := by
    have t := AdjoinRoot.mk_self (f:=m0); change (AdjoinRoot.mk m0) (m X)=0 at t
    simpa only [m,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have compQ (d : k[X]) (l q : k[X]) : AdjoinRoot.mk d (l.comp q)=aeval (AdjoinRoot.mk d q) l := by
    rw [←AdjoinRoot.aeval_eq,aeval_comp,AdjoinRoot.aeval_eq]
  have hd1 : h0 ∣ m0.comp (u X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,m,u,map_ofNat] using fm x hx (characteristic _)
  have hd2 : m0 ∣ h0.comp (v X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,h,v,map_ofNat] using fh y hy (characteristic _)
  have hd3 : h0 ∣ (v X).comp (u X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [v,u,map_ofNat] using rt x hx (characteristic _)
  have hd4 : m0 ∣ (u X).comp (v X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [u,v,map_ofNat] using rr y hy (characteristic _)
  obtain ⟨e,p,q⟩ := liftEq h0 m0 (u X) (v X) hd1 hd2 hd3 hd4
  exact ⟨e,by simpa [u,map_ofNat] using p,by simpa [v,map_ofNat] using q⟩
public def result := (∀ {R : Type} [CommRing R] (z : R),h z=0 → (29:R)=0 →
    u z*(4*(eqA 18 z)^3+27*(eqB 18 27 z)^2)=1728*(4*(eqA 18 z)^3) ∧ IsUnit
      (4*(eqA 18 z)^3+27*(eqB 18 27 z)^2)) ∧
    (h (X:k[X])=(10 + 1*(X:k[X]))*(23 + 1*(X:k[X]))*(25 + 25*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (Irreducible (10 + 1*(X:k[X]))) ∧
    (Irreducible (23 + 1*(X:k[X]))) ∧
    (Irreducible (25 + 25*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (m (X:k[X])=(3 + 1*(X:k[X]))*(19 + 1*(X:k[X]))*(14 + 1*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (Irreducible (3 + 1*(X:k[X]))) ∧
    (Irreducible (19 + 1*(X:k[X]))) ∧
    (Irreducible (14 + 1*(X:k[X]) + 1*(X:k[X])^2)) ∧
    (m (X:k[X])=phi 22 X) ∧
    (3*h (X:k[X])=3*X^4+6*18*X^2+12*27*X-18^2) ∧
    (count 29=27) ∧
    ((1728*(4*(18:k)^3)/(4*18^3+27*27^2):k)=22) ∧
    (∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e (AdjoinRoot.root _)=u
      (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root _))
private lemma complete : result :=
  ⟨fun z h ch => ⟨velu z h ch,isUnit_iff_exists_inv.mpr ⟨_,invertDen z h ch⟩⟩,
    facetsh, irh0, irh1, irh2, facetsm, irm0, irm1, irm2, modEq, divEq,
      by decide +kernel, by decide +kernel, fieldMap⟩
end At29
namespace At31
public abbrev k := ZMod 31
public local instance primeField : Fact (Nat.Prime 31) := ⟨by decide⟩
public def h {R : Type*} [CommRing R] (z : R) := 14 + 8*z + 24*z^2 + 1*z^4
public def m {R : Type*} [CommRing R] (z : R) := 18 + 2*z + 3*z^2 + 22*z^3 + 1*z^4
public def u {R : Type*} [CommRing R] (z : R) := 9 + 20*z + 29*z^2 + 9*z^3
public def v {R : Type*} [CommRing R] (z : R) := 27 + 30*z + 15*z^2 + 12*z^3
private lemma fm {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (31 : R) = 0) : m (u z)=0 := by
  unfold h at hz; dsimp only [m,u]
  linear_combination (1*z + 25*z^2 + 19*z^3 + 16*z^4 + 12*z^5 + 16*z^6 + 27*z^7 + 20*z^8)*hz
    + (738 + 5366*z + 21744*z^2 + 57892*z^3 + 112197*z^4 + 162763*z^5 + 181436*z^6 +
      154903*z^7 + 100841*z^8 + 47846*z^9 + 15050*z^10 + 2727*z^11 + 211*z^12)*ch
private lemma fh {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (31 : R) = 0) : h (v z)=0 := by
  unfold m at hz; dsimp only [h,v]
  linear_combination (7 + 3*z + 26*z^2 + 14*z^3 + 26*z^4 + 29*z^5 + 3*z^6 + 20*z^7 +
    28*z^8)*hz + (17711 + 77452*z + 166395*z^2 + 252715*z^3 + 301273*z^4 + 286719*z^5 +
      226048*z^6 + 149111*z^7 + 80608*z^8 + 36323*z^9 + 12943*z^10 + 3324*z^11 + 668*z^12)*ch
private lemma rt {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (31 : R) = 0) : v (u z)=z := by
  unfold h at hz; dsimp only [v,u]
  linear_combination (11 + 11*z + 3*z^2 + 14*z^3 + 27*z^4 + 6*z^5)*hz + (326 + 2067*z +
    7370*z^2 + 16700*z^3 + 26586*z^4 + 29401*z^5 + 22428*z^6 + 10666*z^7 + 2727*z^8 + 282*z^9)*ch
private lemma rr {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (31 : R) = 0) : u (v z)=z := by
  unfold m at hz; dsimp only [u,v]
  linear_combination (26 + 21*z + 19*z^2 + 20*z^3 + 12*z^4 + 21*z^5)*hz + (6399 + 20569*z +
    32283*z^2 + 38045*z^3 + 34839*z^4 + 24059*z^5 + 13890*z^6 + 6103*z^7 + 1866*z^8 + 501*z^9)*ch
private lemma velu {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch :
    (31 : R) = 0) : u z*(4*(eqA 12 z)^3+27*(eqB 12 2 z)^2)=1728*(4*(eqA 12 z)^3) := by
  unfold h at hz; dsimp only [u,eqA,eqB]
  linear_combination (1 + 30*z + 8*z^2 + 12*z^3 + 8*z^4 + 26*z^5)*hz + (279435106 +
    (-2773412)*z + 231142748*z^2 + 1709780*z^3 + 68278033*z^4 + 1439602*z^5 + 6777492*z^6 +
      230124*z^7 + 22732*z^8 + 7054*z^9)*ch
private lemma invertDen {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch : (31 : R) = 0) :
    (4*(eqA 12 z)^3+27*(eqB 12 2 z)^2)*(6 + 29*z + 15*z^2 + 5*z^3)=1 := by
  unfold h at hz; dsimp only [eqA,eqB]
  linear_combination (10 + 18*z^2 + 4*z^3 + 2*z^4 + 11*z^5)*hz + ((-960027) + (-4355660)*z +
    (-510504)*z^2 + 2438428*z^3 + 1857758*z^4 + 1218754*z^5 + 395066*z^6 + 141872*z^7 +
      11758*z^8 + 3919*z^9)*ch
private lemma characteristic (d : k[X]) : (31:AdjoinRoot d)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of d) (by decide +kernel : (31:k)=0)
private lemma charP : (31:k[X])=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=k)) (by decide +kernel :
    (31:k)=0)
private lemma facetsh : h (X:k[X])=(1 + 1*(X:k[X]))*(14 + 25*(X:k[X]) + 30*(X:k[X])^2 +
    1*(X:k[X])^3) := by unfold h; linear_combination ((-1)*X + (-1)*X^2 + (-1)*X^3)*charP
private lemma irh0 : Irreducible (1 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irh1 : Irreducible (14 + 25*(X:k[X]) + 30*(X:k[X])^2 + 1*(X:k[X])^3) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (14 + 25*(X:k[X]) + 30*(X:k[X])^2 + 1*(X:k[X])^3).natDegree=3 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma facetsm : m (X:k[X])=(22 + 1*(X:k[X]))*(29 + 3*(X:k[X]) + 1*(X:k[X])^3) := by
  unfold m; linear_combination ((-20) + (-3)*X)*charP
private lemma irm0 : Irreducible (22 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irm1 : Irreducible (29 + 3*(X:k[X]) + 1*(X:k[X])^3) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (29 + 3*(X:k[X]) + 1*(X:k[X])^3).natDegree=3 := by compute_degree!
    rw [deg]; decide
  · intro z; change Polynomial.eval z _≠0
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one]; revert z; decide +kernel
private lemma modEq : m (X:k[X])=phi 5 X := by
  unfold m phi
  linear_combination ((-299262602709206709697) + (-59728124662766472758)*X +
    (-16050020810037)*X^2 + (-1018383)*X^3)*charP
private lemma divEq : 3*h (X:k[X])=3*X^4+6*12*X^2+12*2*X-12^2 := by
  unfold h; linear_combination (6)*charP
private lemma fieldMap : ∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e
    (AdjoinRoot.root _)=u (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root
      _) := by
  let h0:=h (X:k[X]); let m0:=m (X:k[X]); let x:=AdjoinRoot.root h0; let y:=AdjoinRoot.root m0
  have hx : h x=0 := by
    have t := AdjoinRoot.mk_self (f:=h0); change (AdjoinRoot.mk h0) (h X)=0 at t
    simpa only [h,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have hy : m y=0 := by
    have t := AdjoinRoot.mk_self (f:=m0); change (AdjoinRoot.mk m0) (m X)=0 at t
    simpa only [m,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have compQ (d : k[X]) (l q : k[X]) : AdjoinRoot.mk d (l.comp q)=aeval (AdjoinRoot.mk d q) l := by
    rw [←AdjoinRoot.aeval_eq,aeval_comp,AdjoinRoot.aeval_eq]
  have hd1 : h0 ∣ m0.comp (u X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,m,u,map_ofNat] using fm x hx (characteristic _)
  have hd2 : m0 ∣ h0.comp (v X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,h,v,map_ofNat] using fh y hy (characteristic _)
  have hd3 : h0 ∣ (v X).comp (u X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [v,u,map_ofNat] using rt x hx (characteristic _)
  have hd4 : m0 ∣ (u X).comp (v X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [u,v,map_ofNat] using rr y hy (characteristic _)
  obtain ⟨e,p,q⟩ := liftEq h0 m0 (u X) (v X) hd1 hd2 hd3 hd4
  exact ⟨e,by simpa [u,map_ofNat] using p,by simpa [v,map_ofNat] using q⟩
public def result := (∀ {R : Type} [CommRing R] (z : R),h z=0 → (31:R)=0 →
    u z*(4*(eqA 12 z)^3+27*(eqB 12 2 z)^2)=1728*(4*(eqA 12 z)^3) ∧ IsUnit
      (4*(eqA 12 z)^3+27*(eqB 12 2 z)^2)) ∧
    (h (X:k[X])=(1 + 1*(X:k[X]))*(14 + 25*(X:k[X]) + 30*(X:k[X])^2 + 1*(X:k[X])^3)) ∧
    (Irreducible (1 + 1*(X:k[X]))) ∧
    (Irreducible (14 + 25*(X:k[X]) + 30*(X:k[X])^2 + 1*(X:k[X])^3)) ∧
    (m (X:k[X])=(22 + 1*(X:k[X]))*(29 + 3*(X:k[X]) + 1*(X:k[X])^3)) ∧
    (Irreducible (22 + 1*(X:k[X]))) ∧
    (Irreducible (29 + 3*(X:k[X]) + 1*(X:k[X])^3)) ∧
    (m (X:k[X])=phi 5 X) ∧
    (3*h (X:k[X])=3*X^4+6*12*X^2+12*2*X-12^2) ∧
    (count 31=30) ∧
    ((1728*(4*(12:k)^3)/(4*12^3+27*2^2):k)=5) ∧
    (∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e (AdjoinRoot.root _)=u
      (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root _))
private lemma complete : result :=
  ⟨fun z h ch => ⟨velu z h ch,isUnit_iff_exists_inv.mpr ⟨_,invertDen z h ch⟩⟩,
    facetsh, irh0, irh1, facetsm, irm0, irm1, modEq, divEq,
      by decide +kernel, by decide +kernel, fieldMap⟩
end At31
namespace At43
public abbrev k := ZMod 43
public local instance primeField : Fact (Nat.Prime 43) := ⟨by decide⟩
public def h {R : Type*} [CommRing R] (z : R) := 23 + 2*z + 38*z^2 + 1*z^4
public def m {R : Type*} [CommRing R] (z : R) := 16 + 20*z + 30*z^2 + 37*z^3 + 1*z^4
public def u {R : Type*} [CommRing R] (z : R) := 7 + 26*z + 18*z^2 + 5*z^3
public def v {R : Type*} [CommRing R] (z : R) := 35 + 40*z + 5*z^2 + 28*z^3
private lemma fm {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (43 : R) = 0) : m (u z)=0 := by
  unfold h at hz; dsimp only [m,u]
  linear_combination (37 + 3*z + 6*z^2 + 1*z^3 + 35*z^4 + 3*z^5 + 10*z^6 + 13*z^7 +
    23*z^8)*hz + (369 + 4381*z + 20308*z^2 + 51374*z^3 + 80736*z^4 + 87564*z^5 + 69379*z^6 +
      41368*z^7 + 18572*z^8 + 6154*z^9 + 1412*z^10 + 209*z^11 + 14*z^12)*ch
private lemma fh {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (43 : R) = 0) : h (v z)=0 := by
  unfold m at hz; dsimp only [h,v]
  linear_combination (8 + 20*z + 13*z^2 + 7*z^3 + 25*z^4 + 35*z^5 + 4*z^6 + 8*z^7 +
    14*z^8)*hz + (35980 + 162000*z + 295134*z^2 + 390476*z^3 + 526794*z^4 + 525183*z^5 +
      416742*z^6 + 376070*z^7 + 221107*z^8 + 115539*z^9 + 84400*z^10 + 10198*z^11 + 14294*z^12)*ch
private lemma rt {R : Type*} [CommRing R] (z : R) (hz : h z = 0)
    (ch : (43 : R) = 0) : v (u z)=z := by
  unfold h at hz; dsimp only [v,u]
  linear_combination (25 + 2*z + 10*z^2 + 17*z^3 + 3*z^4 + 17*z^5)*hz + (223 + 2553*z +
    11064*z^2 + 24833*z^3 + 31812*z^4 + 25517*z^5 + 13281*z^6 + 4419*z^7 + 879*z^8 + 81*z^9)*ch
private lemma rr {R : Type*} [CommRing R] (z : R) (hz : m z = 0)
    (ch : (43 : R) = 0) : u (v z)=z := by
  unfold m at hz; dsimp only [u,v]
  linear_combination (15 + 25*z + 10*z^2 + 31*z^3 + 34*z^4 + 24*z^5)*hz + (5514 + 18273*z +
    22465*z^2 + 25249*z^3 + 31337*z^4 + 19457*z^5 + 13760*z^6 + 11137*z^7 + 1346*z^8 + 2552*z^9)*ch
private lemma velu {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch :
    (43 : R) = 0) : u z*(4*(eqA 19 z)^3+27*(eqB 19 22 z)^2)=1728*(4*(eqA 19 z)^3) := by
  unfold h at hz; dsimp only [u,eqA,eqB]
  linear_combination (6 + 19*z + 26*z^2 + 25*z^3 + 4*z^4 + 25*z^5)*hz + (802049730 +
    (-2166395)*z + 435206628*z^2 + 13893601*z^3 + 81530776*z^4 + 2422316*z^5 + 5094744*z^6 +
      150675*z^7 + 10172*z^8 + 2825*z^9)*ch
private lemma invertDen {R : Type*} [CommRing R] (z : R) (hz : h z = 0) (ch : (43 : R) = 0) :
    (4*(eqA 19 z)^3+27*(eqB 19 22 z)^2)*(15 + 26*z + 13*z^2 + 24*z^3)=1 := by
  unfold h at hz; dsimp only [eqA,eqB]
  linear_combination (19 + 18*z + 29*z^2 + 13*z^3 + 22*z^4 + 34*z^5)*hz +
    ((-3653826) + 2595772*z + 14636049*z^2 + 6706821*z^3 + 18067701*z^4 + 5107098*z^5 +
      1615269*z^6 + 667485*z^7 + 7346*z^8 + 13562*z^9)*ch
private lemma characteristic (d : k[X]) : (43:AdjoinRoot d)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of d) (by decide +kernel : (43:k)=0)
private lemma charP : (43:k[X])=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R:=k)) (by decide +kernel :
    (43:k)=0)
private lemma facetsh : h (X:k[X])=(10 + 1*(X:k[X]))*(15 + 1*(X:k[X]))*(25 + 1*(X:k[X]))*(36
    + 1*(X:k[X])) := by
      unfold h; linear_combination ((-3139) + (-736)*X + (-59)*X^2 + (-2)*X^3)*charP
private lemma irh0 : Irreducible (10 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irh1 : Irreducible (15 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irh2 : Irreducible (25 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irh3 : Irreducible (36 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma facetsm : m (X:k[X])=(7 + 1*(X:k[X]))*(8 + 1*(X:k[X]))*(9 + 1*(X:k[X]))*(13 +
    1*(X:k[X])) := by unfold m; linear_combination ((-152) + (-69)*X + (-11)*X^2)*charP
private lemma irm0 : Irreducible (7 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irm1 : Irreducible (8 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irm2 : Irreducible (9 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma irm3 : Irreducible (13 + 1*(X:k[X])) := by
  apply irreducible_of_degree_eq_one; compute_degree!
private lemma modEq : m (X:k[X])=phi 35 X := by
  unfold m phi
  linear_combination ((-1510243265663249895363) + (-42522259669244447360)*X +
    (-17852626314240)*X^2 + (-48996)*X^3)*charP
private lemma divEq : 3*h (X:k[X])=3*X^4+6*19*X^2+12*22*X-19^2 := by
  unfold h; linear_combination (10 + (-6)*X)*charP
private lemma fieldMap : ∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e
    (AdjoinRoot.root _)=u (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root
      _) := by
  let h0:=h (X:k[X]); let m0:=m (X:k[X]); let x:=AdjoinRoot.root h0; let y:=AdjoinRoot.root m0
  have hx : h x=0 := by
    have t := AdjoinRoot.mk_self (f:=h0); change (AdjoinRoot.mk h0) (h X)=0 at t
    simpa only [h,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have hy : m y=0 := by
    have t := AdjoinRoot.mk_self (f:=m0); change (AdjoinRoot.mk m0) (m X)=0 at t
    simpa only [m,map_add,map_mul,map_pow,map_one,map_ofNat,AdjoinRoot.mk_X] using t
  have compQ (d : k[X]) (l q : k[X]) : AdjoinRoot.mk d (l.comp q)=aeval (AdjoinRoot.mk d q) l := by
    rw [←AdjoinRoot.aeval_eq,aeval_comp,AdjoinRoot.aeval_eq]
  have hd1 : h0 ∣ m0.comp (u X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,m,u,map_ofNat] using fm x hx (characteristic _)
  have hd2 : m0 ∣ h0.comp (v X) := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [compQ]
    simpa [h0,m0,h,v,map_ofNat] using fh y hy (characteristic _)
  have hd3 : h0 ∣ (v X).comp (u X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [v,u,map_ofNat] using rt x hx (characteristic _)
  have hd4 : m0 ∣ (u X).comp (v X)-X := by
    apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,sub_eq_zero,compQ]
    simpa [u,v,map_ofNat] using rr y hy (characteristic _)
  obtain ⟨e,p,q⟩ := liftEq h0 m0 (u X) (v X) hd1 hd2 hd3 hd4
  exact ⟨e,by simpa [u,map_ofNat] using p,by simpa [v,map_ofNat] using q⟩
public def result := (∀ {R : Type} [CommRing R] (z : R),h z=0 → (43:R)=0 →
    u z*(4*(eqA 19 z)^3+27*(eqB 19 22 z)^2)=1728*(4*(eqA 19 z)^3) ∧ IsUnit
      (4*(eqA 19 z)^3+27*(eqB 19 22 z)^2)) ∧
    (h (X:k[X])=(10 + 1*(X:k[X]))*(15 + 1*(X:k[X]))*(25 + 1*(X:k[X]))*(36 + 1*(X:k[X]))) ∧
    (Irreducible (10 + 1*(X:k[X]))) ∧
    (Irreducible (15 + 1*(X:k[X]))) ∧
    (Irreducible (25 + 1*(X:k[X]))) ∧
    (Irreducible (36 + 1*(X:k[X]))) ∧
    (m (X:k[X])=(7 + 1*(X:k[X]))*(8 + 1*(X:k[X]))*(9 + 1*(X:k[X]))*(13 + 1*(X:k[X]))) ∧
    (Irreducible (7 + 1*(X:k[X]))) ∧
    (Irreducible (8 + 1*(X:k[X]))) ∧
    (Irreducible (9 + 1*(X:k[X]))) ∧
    (Irreducible (13 + 1*(X:k[X]))) ∧
    (m (X:k[X])=phi 35 X) ∧
    (3*h (X:k[X])=3*X^4+6*19*X^2+12*22*X-19^2) ∧
    (count 43=36) ∧
    ((1728*(4*(19:k)^3)/(4*19^3+27*22^2):k)=35) ∧
    (∃ e : AdjoinRoot (m (X:k[X])) ≃ₐ[k] AdjoinRoot (h (X:k[X])),e (AdjoinRoot.root _)=u
      (AdjoinRoot.root _) ∧ e.symm (AdjoinRoot.root _)=v (AdjoinRoot.root _))
private lemma complete : result :=
  ⟨fun z h ch => ⟨velu z h ch,isUnit_iff_exists_inv.mpr ⟨_,invertDen z h ch⟩⟩,
    facetsh, irh0, irh1, irh2, irh3, facetsm, irm0, irm1, irm2, irm3,
      modEq, divEq, by decide +kernel, by decide +kernel, fieldMap⟩
end At43
end
end AddressAlgebras
open AddressAlgebras

/-- **Five Frobenius cycle types in the three-isogeny algebras of Atkin’s curve.**
Reduce y²=x³+105x+78153 modulo p=11,19,29,31,43. Writing y²=x³+Ax+B, the pairs (A,B) are
(6,9),(10,6),(18,27),(12,2),(19,22). Their j-invariants are 7,8,22,5,35 and their traces
are 2,−3,3,2,8. The two algebras are defined by h(X)=X⁴+2AX²+4BX−A²/3 and m(T)=Φ₃(j,T).
The coefficients of m from the constant through the cubic term are respectively (5,5,4,0),
(12,1,10,2),(15,17,6,23),(18,2,3,22),(16,20,30,37); its leading coefficient is one.

For a kernel abscissa x, Vélu gives A′=−9A−30x², B′=−27B−42Ax−70x³. The image of T is
1728·4A′³/(4A′³+27B′²), with unit denominator. Its coefficients in ascending powers of X
are (4,9,6,9),(4,9,7,18),(6,5,26,12),(9,20,29,9),(7,26,18,5). The inverse sends X to the
polynomial in T with coefficients (8,7,6,7),(0,2,11,6),(5,19,7,12),(27,30,15,12),(35,40,5,28).
The separable factors of each pair of quartics have degrees (4),(2,2),(1,1,2),(1,3),(1,1,1,1).
Thus all five Frobenius cycle types occur on the four geometric targets. The geometric
interpretation uses the three-division and modular equations and the short Vélu formula.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[pp. 220–221,235–242](https://reneschoof.github.io/ctg.pdf#page=18). These are finite small-prime specializations of the introductory curve. -/
public theorem five_frobenius_cycle_types_in_the_three_isogeny_algebras_of_atkins_curve :
    At11.result ∧ At19.result ∧ At29.result ∧ At31.result ∧ At43.result :=
  ⟨At11.complete,At19.complete,At29.complete,At31.complete,At43.complete⟩
end MetaMathlibExt
