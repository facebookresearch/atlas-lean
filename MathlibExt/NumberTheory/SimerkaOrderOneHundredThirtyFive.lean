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
namespace PeriodOneThirtyFive

open BinaryQuadraticForm BinaryQuadraticForm.FormClass
private abbrev D : ℤ := -10079
@[expose] public local instance nonsquare : Fact (¬IsSquare (-10079:ℤ)) :=
  ⟨by rintro ⟨x,h⟩; nlinarith [sq_nonneg x]⟩
@[expose] public local instance residueFour : Fact ((-10079:ℤ)%4=0 ∨ (-10079:ℤ)%4=1) := ⟨by decide⟩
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
private lemma pow2 : c (5,1,504)^2=c (25,11,102) := by
  rw [show 2=1+1 by decide,pow_add]
  simp only [pow_one]
  exact product (5,1,504) (5,1,504) (25,11,102)
    5 504 (-1009) 102 (1,-101,0,1) (0,-1,1,-1) (-1,0,-5,-1)
private lemma pow3 : c (5,1,504)^3=c (36,17,72) := by
  rw [show 3=1+2 by decide,pow_add]
  simp only [pow_one, pow2]
  exact product (5,1,504) (25,11,102) (36,17,72)
    5 102 (-419) 91 (1,-42,0,1) (0,-1,1,-2) (-1,-1,-2,-3)
private lemma pow6 : c (5,1,504)^6=c (2,-1,1260) := by
  rw [show 6=3+3 by decide,pow_add]
  simp only [pow3]
  exact product (36,17,72) (36,17,72) (2,-1,1260)
    36 125 161 2 (1,2,0,1) (-1,0,-1,-1) (0,-1,1,40)
private lemma pow4 : c (5,1,504)^4=c (50,39,58) := by
  rw [show 4=2+2 by decide,pow_add]
  simp only [pow2]
  exact product (25,11,102) (25,11,102) (50,39,58)
    25 102 (-1439) 204 (1,-29,0,1) (0,-1,1,-7) (2,1,7,4)
private lemma pow7 : c (5,1,504)^7=c (10,-9,254) := by
  rw [show 7=3+4 by decide,pow_add]
  simp only [pow3, pow4]
  exact product (36,17,72) (50,39,58) (10,-9,254)
    36 625 (-17839) 3536 (1,-248,0,1) (-3,43,-1,14) (2,15,5,38)
private lemma pow8 : c (5,1,504)^8=c (50,11,51) := by
  rw [show 8=4+4 by decide,pow_add]
  simp only [pow4]
  exact product (50,39,58) (50,39,58) (50,11,51)
    50 147 (-3961) 534 (1,-40,0,1) (-1,14,-1,13) (-1,3,-4,11)
private lemma pow15 : c (5,1,504)^15=c (9,-1,280) := by
  rw [show 15=7+8 by decide,pow_add]
  simp only [pow7, pow8]
  exact product (10,-9,254) (50,11,51) (9,-1,280)
    10 51 91 9 (1,5,0,1) (0,-1,1,1) (0,-1,1,5)
private lemma pow16 : c (5,1,504)^16=c (45,-19,58) := by
  rw [show 16=8+8 by decide,pow_add]
  simp only [pow8]
  exact product (50,11,51) (50,11,51) (45,-19,58)
    50 51 1111 122 (1,11,0,1) (0,-1,1,11) (-1,-1,5,4)
private lemma pow32 : c (5,1,504)^32=c (7,1,360) := by
  rw [show 32=16+16 by decide,pow_add]
  simp only [pow16]
  exact product (45,-19,58) (45,-19,58) (7,1,360)
    45 58 251 7 (1,3,0,1) (0,-1,1,2) (0,-1,1,18)
private lemma pow5 : c (5,1,504)^5=c (10,-1,252) := by
  rw [show 5=2+3 by decide,pow_add]
  simp only [pow2, pow3]
  exact product (25,11,102) (36,17,72) (10,-1,252)
    25 36 161 10 (1,3,0,1) (1,2,0,1) (0,-1,1,8)
private lemma pow9 : c (5,1,504)^9=c (18,17,144) := by
  rw [show 9=4+5 by decide,pow_add]
  simp only [pow4, pow5]
  exact product (50,39,58) (10,-1,252) (18,17,144)
    50 261 (-5761) 636 (1,-58,0,1) (-1,12,-1,11) (2,3,9,14)
private lemma pow18 : c (5,1,504)^18=c (8,-1,315) := by
  rw [show 18=9+9 by decide,pow_add]
  simp only [pow9]
  exact product (18,17,144) (18,17,144) (8,-1,315)
    18 179 305 8 (1,8,0,1) (-1,0,-1,-1) (0,-1,1,19)
private lemma pow10 : c (5,1,504)^10=c (29,19,90) := by
  rw [show 10=5+5 by decide,pow_add]
  simp only [pow5]
  exact product (10,-1,252) (10,-1,252) (29,19,90)
    10 261 (-541) 29 (1,-27,0,1) (-1,2,-1,1) (0,-1,1,-9)
private lemma pow19 : c (5,1,504)^19=c (40,31,69) := by
  rw [show 19=9+10 by decide,pow_add]
  simp only [pow9, pow10]
  exact product (18,17,144) (29,19,90) (40,31,69)
    18 29 (-271) 40 (1,-8,0,1) (1,-5,0,1) (0,-1,1,-3)
private lemma pow37 : c (5,1,504)^37=c (42,41,70) := by
  rw [show 37=18+19 by decide,pow_add]
  simp only [pow18, pow19]
  exact product (8,-1,315) (40,31,69) (42,41,70)
    8 69 383 71 (1,24,0,1) (0,-1,1,3) (-1,-1,3,2)
private lemma pow38 : c (5,1,504)^38=c (14,-13,183) := by
  rw [show 38=19+19 by decide,pow_add]
  simp only [pow19]
  exact product (40,31,69) (40,31,69) (14,-13,183)
    40 69 2591 609 (1,32,0,1) (0,-1,1,19) (-1,6,2,-13)
private lemma pow75 : c (5,1,504)^75=c (3,-1,840) := by
  rw [show 75=37+38 by decide,pow_add]
  simp only [pow37, pow38]
  exact product (42,41,70) (14,-13,183) (3,-1,840)
    42 265 (-7351) 1214 (1,-88,0,1) (-2,27,1,-14) (-1,-11,-3,-34)
private lemma pow13 : c (5,1,504)^13=c (20,-9,127) := by
  rw [show 13=6+7 by decide,pow_add]
  simp only [pow6, pow7]
  exact product (2,-1,1260) (10,-9,254) (20,-9,127)
    2 255 499 127 (1,125,0,1) (-1,0,-1,-1) (-1,0,2,-1)
private lemma pow14 : c (5,1,504)^14=c (45,-1,56) := by
  rw [show 14=7+7 by decide,pow_add]
  simp only [pow7]
  exact product (10,-9,254) (10,-9,254) (45,-1,56)
    10 273 (-1609) 238 (1,-80,0,1) (-1,2,1,-3) (-1,-2,-3,-7)
private lemma pow27 : c (5,1,504)^27=c (36,-1,70) := by
  rw [show 27=13+14 by decide,pow_add]
  simp only [pow13, pow14]
  exact product (20,-9,127) (45,-1,56) (36,-1,70)
    20 267 (-4049) 768 (1,-101,0,1) (-1,8,-2,15) (3,-2,8,-5)
private lemma pow11 : c (5,1,504)^11=c (20,-1,126) := by
  rw [show 11=5+6 by decide,pow_add]
  simp only [pow5, pow6]
  exact product (10,-1,252) (2,-1,1260) (20,-1,126)
    10 1261 2519 126 (1,126,0,1) (-1,0,-1,-1) (-1,0,10,-1)
private lemma pow22 : c (5,1,504)^22=c (42,13,61) := by
  rw [show 22=11+11 by decide,pow_add]
  simp only [pow11]
  exact product (20,-1,126) (20,-1,126) (42,13,61)
    20 147 (-841) 61 (1,-21,0,1) (-1,2,1,-3) (-1,0,-7,-1)
private lemma pow12 : c (5,1,504)^12=c (4,-1,630) := by
  rw [show 12=6+6 by decide,pow_add]
  simp only [pow6]
  exact product (2,-1,1260) (2,-1,1260) (4,-1,630)
    2 1261 2519 630 (1,630,0,1) (-1,0,-1,-1) (-1,0,2,-1)
private lemma pow23 : c (5,1,504)^23=c (51,23,52) := by
  rw [show 23=11+12 by decide,pow_add]
  simp only [pow11, pow12]
  exact product (20,-1,126) (4,-1,630) (51,23,52)
    20 633 (-11401) 2567 (1,-285,0,1) (-1,10,-1,9) (-4,5,-9,11)
private lemma pow45 : c (5,1,504)^45=c (27,-17,96) := by
  rw [show 45=22+23 by decide,pow_add]
  simp only [pow22, pow23]
  exact product (42,13,61) (51,23,52) (27,-17,96)
    42 305 8161 1300 (1,97,0,1) (-1,-13,-2,-27) (-1,7,3,-22)
private lemma pow17 : c (5,1,504)^17=c (40,-1,63) := by
  rw [show 17=8+9 by decide,pow_add]
  simp only [pow8, pow9]
  exact product (50,11,51) (18,17,144) (40,-1,63)
    50 179 2811 221 (1,28,0,1) (-1,-7,-1,-8) (-1,2,6,-13)
private lemma pow33 : c (5,1,504)^33=c (35,1,72) := by
  rw [show 33=16+17 by decide,pow_add]
  simp only [pow16, pow17]
  exact product (45,-19,58) (40,-1,63) (35,1,72)
    45 104 (-1999) 214 (1,-22,0,1) (-1,9,1,-10) (-1,2,-5,9)
private lemma pow34 : c (5,1,504)^34=c (42,-29,65) := by
  rw [show 34=17+17 by decide,pow_add]
  simp only [pow17]
  exact product (40,-1,63) (40,-1,63) (42,-29,65)
    40 63 (-881) 78 (1,-11,0,1) (0,-1,1,-7) (-1,1,-6,5)
private lemma pow67 : c (5,1,504)^67=c (30,-29,91) := by
  rw [show 67=33+34 by decide,pow_add]
  simp only [pow33, pow34]
  exact product (35,1,72) (42,-29,65) (30,-29,91)
    35 78 (-2239) 460 (1,-32,0,1) (-1,15,-1,14) (-2,3,-5,7)
private lemma pow68 : c (5,1,504)^68=c (30,29,91) := by
  rw [show 68=34+34 by decide,pow_add]
  simp only [pow34]
  exact product (42,-29,65) (42,-29,65) (30,29,91)
    42 65 2239 460 (1,27,0,1) (0,-1,1,17) (2,3,-5,-7)
private lemma pow135 : c (5,1,504)^135=c (1,1,2520) := by
  rw [show 135=67+68 by decide,pow_add]
  simp only [pow67, pow68]
  exact product (30,-29,91) (30,29,91) (1,1,2520)
    30 91 (-29) 1 (1,0,0,1) (0,-1,1,0) (0,-1,1,-14)

/-- **A form of order 135 at discriminant minus 10079.**
In the proper class group of primitive binary quadratic forms take Q=(5,1,504). Its powers
3, 6, 15, 32 and 75 have reduced representatives (36,17,72), (2,−1,1260), (9,−1,280),
(7,1,360) and (3,−1,840). Its 135th power is principal, but the 27th and 45th powers are not:
their reduced leading coefficients are 36 and 27. Consequently Q has exact order 135. This
computes the order of one form, without assuming it generates the whole class group.

Source: Franz Lemmermeyer, *Václav Šimerka: Quadratic Forms and Factorization*, [§3, pp. 5–6](https://arxiv.org/pdf/1201.0282#page=5).
Proper integral changes of variables certify each composition. -/
public theorem _root_.MetaMathlibExt.a_form_of_order_135_at_discriminant_minus_10079 :
    let Q := mk (D:=(-10079)) 5 1 504 (by decide) (by decide)
    Q^3=mk (D:=(-10079)) 36 17 72 (by decide) (by decide) ∧
    Q^6=mk (D:=(-10079)) 2 (-1) 1260 (by decide) (by decide) ∧
    Q^15=mk (D:=(-10079)) 9 (-1) 280 (by decide) (by decide) ∧
    Q^32=mk (D:=(-10079)) 7 1 360 (by decide) (by decide) ∧
    Q^75=mk (D:=(-10079)) 3 (-1) 840 (by decide) (by decide) ∧
    Q^27=mk (D:=(-10079)) 36 (-1) 70 (by decide) (by decide) ∧
    Q^45=mk (D:=(-10079)) 27 (-17) 96 (by decide) (by decide) ∧
    Q^135=1 ∧ orderOf Q=135 := by
  intro Q
  have h : Q^135=1 := pow135
  have n27 : Q^27≠1 := by
    change c (5,1,504)^27≠1; rw [pow27]
    exact notOne _ _ (by norm_num [IsGaussReduced,discrim]) (by decide)
  have n45 : Q^45≠1 := by
    change c (5,1,504)^45≠1; rw [pow45]
    exact notOne _ _ (by norm_num [IsGaussReduced,discrim]) (by decide)
  refine ⟨pow3,pow6,pow15,pow32,pow75,pow27,pow45,h,orderOf_eq_of_pow_and_pow_div_prime h ?_⟩
  intro p hp hd
  have f : p ∈ (135:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
  rw [show (135:ℕ).primeFactors={3,5} by decide +kernel] at f
  rcases Finset.mem_insert.mp f with rfl|z
  · exact n45
  · obtain rfl := Finset.mem_singleton.mp z; exact n27

end PeriodOneThirtyFive
end MetaMathlibExt
