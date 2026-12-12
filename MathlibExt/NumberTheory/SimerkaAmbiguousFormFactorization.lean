/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroup
public import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import Mathlib.Tactic

namespace MetaMathlibExt
namespace AmbiguousFactor

open BinaryQuadraticForm BinaryQuadraticForm.FormClass
private abbrev D : ℤ := -32137459
@[expose] public local instance nonsquare : Fact (¬IsSquare (-32137459:ℤ)) :=
  ⟨by rintro ⟨x,h⟩; nlinarith [sq_nonneg x]⟩
@[expose] public local instance residueFour :
    Fact ((-32137459:ℤ)%4=0 ∨ (-32137459:ℤ)%4=1) := ⟨by decide⟩
private abbrev T := ℤ × ℤ × ℤ
private abbrev Mat := ℤ × ℤ × ℤ × ℤ
private def valid (t : T) := discrim t.1 t.2.1 t.2.2=D ∧ Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2=1
private instance validDec (t : T) : Decidable (valid t) := by unfold valid; infer_instance
private def c (t : T) (h : valid t := by decide +kernel) : FormClass D := mk _ _ _ h.1 h.2
private def eqTest (F G : T) (m : Mat) : Prop :=
  let (a,b,c) := F; let (p,q,r,s) := m
  p*s-q*r=1 ∧ G=(a*p^2+b*p*r+c*r^2,2*a*p*q+b*(p*s+q*r)+2*c*r*s,a*q^2+b*q*s+c*s^2)
private instance eqDec (F G : T) (m : Mat) : Decidable (eqTest F G m) := by
  unfold eqTest; infer_instance
private lemma changeForm {F G : T} {m : Mat} (h : eqTest F G m) (f : valid F) (g : valid G) :
    c F f=c G g := mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr
      ⟨m.1,m.2.1,m.2.2.1,m.2.2.2,h⟩)
private def test (F G H : T) (u v b j : ℤ) (M N P : Mat) :=
  let A := (u,b,j*v); let B := (v,b,j*u); let C := (u*v,b,j)
  valid A ∧ valid B ∧ valid C ∧ eqTest F A M ∧ eqTest G B N ∧ eqTest C H P
private instance testDec (F G H : T) (u v b j : ℤ) (M N P : Mat) :
    Decidable (test F G H u v b j M N P) := by unfold test; infer_instance
private lemma product (F G H : T) (u v b j : ℤ) (M N P : Mat)
    (h : test F G H u v b j M N P := by decide +kernel)
    (f : valid F := by decide +kernel) (g : valid G := by decide +kernel)
    (w : valid H := by decide +kernel) : c F f*c G g=c H w := by
  obtain ⟨ha,hb,hc,ea,eb,ec⟩ := h
  rw [changeForm ea f ha,changeForm eb g hb,←changeForm ec hc w]
  exact mk_mul_mk (j:=j) rfl rfl
private lemma notOne (F : T) (f : valid F) (red : IsGaussReduced F.1 F.2.1 F.2.2) (ne : F.1 ≠ 1) :
    c F f≠1 := by
  intro e; rw [one_def] at e; have h := mk_eq_mk_iff.mp e
  have eq := GaussClassNumberTotient.eq_of_equiv_of_reduced red
    (show IsGaussReduced 1 (D%2) ((D%2-D)/4) by norm_num [D,IsGaussReduced,discrim]) h
  exact ne (congrArg Prod.fst eq)
private lemma pow2 : c (5,1,1606873)^2=c (25,21,321379) := by
  rw [show 2=1+1 by decide,pow_add]
  simp only [pow_one]
  exact product (5,1,1606873) (5,1,1606873) (25,21,321379)
    5 1606873 6427491 1285499 (1,642749,0,1) (0,-1,1,2) (2,1,-5,-2)
private lemma pow3 : c (5,1,1606873)^3=c (125,71,64285) := by
  rw [show 3=1+2 by decide,pow_add]
  simp only [pow_one, pow2]
  exact product (5,1,1606873) (25,21,321379) (125,71,64285)
    5 321379 (-642779) 64285 (1,-64278,0,1) (0,-1,1,-1) (-1,0,-5,-1)
private lemma pow6 : c (5,1,1606873)^6=c (2137,-1523,4031) := by
  rw [show 6=3+3 by decide,pow_add]
  simp only [pow3]
  exact product (125,71,64285) (125,71,64285) (2137,-1523,4031)
    125 64481 2063071 132017 (1,8252,0,1) (-1,-15,-1,-16) (-5,6,39,-47)
private lemma pow4 : c (5,1,1606873)^4=c (625,71,12857) := by
  rw [show 4=2+2 by decide,pow_add]
  simp only [pow2]
  exact product (25,21,321379) (25,21,321379) (625,71,12857)
    25 321379 (-642779) 12857 (1,-12856,0,1) (0,-1,1,-1) (-1,0,-25,-1)
private lemma pow7 : c (5,1,1606873)^7=c (929,-893,8863) := by
  rw [show 7=3+4 by decide,pow_add]
  simp only [pow3, pow4]
  exact product (125,71,64285) (625,71,12857) (929,-893,8863)
    125 12857 77071 929 (1,308,0,1) (0,-1,1,3) (0,-1,1,41)
private lemma pow13 : c (5,1,1606873)^13=c (2483,539,3265) := by
  rw [show 13=6+7 by decide,pow_add]
  simp only [pow6, pow7]
  exact product (2137,-1523,4031) (929,-893,8863) (2483,539,3265)
    2137 929 515631 33485 (1,121,0,1) (1,278,0,1) (-3,1,23,-8)
private lemma pow26 : c (5,1,1606873)^26=c (121,25,66401) := by
  rw [show 26=13+13 by decide,pow_add]
  simp only [pow13]
  exact product (2483,539,3265) (2483,539,3265) (121,25,66401)
    2483 3265 (-6941929) 1486075 (1,-1398,0,1) (0,-1,1,-1063) (-3,-86,-7,-201)

/-- **An ambiguous form that factors 32137459.**
At discriminant −32137459 take the proper classes Q=(5,1,1606873) and R=(11,3,730397).
The 26th power of Q is the square of R, represented by (121,25,66401). But Q¹³ differs from
R: their quotient has reduced representative (1511,1511,5695) and has exact order two.
The equal first and middle coefficients in this form give the nontrivial factorization
32137459=1511·21269 directly from its discriminant.

Source: Franz Lemmermeyer, *Václav Šimerka: Quadratic Forms and Factorization*, [§4, p. 10](https://arxiv.org/pdf/1201.0282#page=10).
The proof computes the class products by proper integral changes of variables. -/
public theorem _root_.MetaMathlibExt.an_ambiguous_form_that_factors_32137459 :
    let Q := mk (D:=(-32137459)) 5 1 1606873 (by decide) (by decide)
    let R := mk (D:=(-32137459)) 11 3 730397 (by decide) (by decide)
    Q^13=mk (D:=(-32137459)) 2483 539 3265 (by decide) (by decide) ∧
    Q^26=mk (D:=(-32137459)) 121 25 66401 (by decide) (by decide) ∧ Q^26=R^2 ∧
    Q^13*R⁻¹=mk (D:=(-32137459)) 1511 1511 5695 (by decide) (by decide) ∧
    orderOf (Q^13*R⁻¹)=2 ∧ (32137459:ℤ)=1511*(4*5695-1511) ∧ (4*5695-1511:ℤ)=21269 := by
  intro Q R
  have hr : R^2=c (121,25,66401) := by
    rw [pow_two]; exact product (11,3,730397) (11,3,730397) (121,25,66401)
      11 730397 (-1460797) 66401 (1,-66400,0,1) (0,-1,1,-1) (-1,0,-11,-1)
  have h : Q^13*R⁻¹=c (1511,1511,5695) := by
    change c (5,1,1606873)^13*c (11,-3,730397)=c (1511,1511,5695); rw [pow13]
    exact product (2483,539,3265) (11,-3,730397) (1511,1511,5695)
      2483 11 (-24291) 5695 (1,-5,0,1) (1,-1104,0,1) (-1,-1,-2,-3)
  refine ⟨pow13,pow26,pow26.trans hr.symm,h,?_,by decide,by decide⟩
  rw [h]; apply orderOf_eq_prime
  · rw [pow_two]; exact product (1511,1511,5695) (1511,1511,5695) (1,1,8034365)
      1511 5695 (-1511) 1 (1,-1,0,1) (0,-1,1,0) (0,-1,1,-755)
  · exact notOne _ _ (by norm_num [IsGaussReduced,discrim]) (by decide)

end AmbiguousFactor
end MetaMathlibExt
