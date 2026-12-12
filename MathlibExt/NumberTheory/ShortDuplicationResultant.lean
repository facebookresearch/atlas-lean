/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Polynomial

/-- The homogenized abscissa numerator in the duplication formula on a short equation. -/
public def shortDoubleNum (A B u v : ℤ) : ℤ :=
  (3*u^2+A*v^2)^2-8*u*(u^3+A*u*v^2+B*v^3)
/-- The homogeneous denominator paired with the duplication numerator. -/
public def shortDoubleDen (A B u v : ℤ) : ℤ := 4*v*(u^3+A*u*v^2+B*v^3)
private def disc (A B : ℤ) := -16*(4*A^3+27*B^2)
private def cubic (A B : ℤ) : ℤ[X] := X^3+C A*X+C B
private def slopeP (A : ℤ) : ℤ[X] := 3*X^2+C A
private def linP (A B : ℤ) : ℤ[X] := C (2*A)*X+C (3*B)

private lemma quadraticLinear (A B : ℤ) :
    resultant (slopeP A) (linP A B) 2 1 = 4 * A ^ 3 + 27 * B ^ 2 := by
  have M : sylvester (slopeP A) (linP A B) 2 1 =
      !![3*B,0,A;2*A,3*B,0;0,2*A,3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sylvester,Fin.addCases,slopeP,linP,coeff_X_pow,coeff_X,coeff_C] <;>
      first | (rw [← C_eq_intCast]; exact coeff_C_of_ne_zero (by decide))
  rw [resultant,M,Matrix.det_fin_three]; norm_num; ring

private lemma calcRes (A B : ℤ) :
    resultant ((slopeP A) ^ 2 + cubic A B * (-8 * X)) (C 4 * cubic A B) 4 4 = (disc A B) ^ 2 := by
  let f := cubic A B; let H := slopeP A; let L := linP A B
  let F := H^2+f*(-8*X)
  have dH : H.natDegree=2 := by dsimp [H,slopeP]; compute_degree!
  have df : f.natDegree=3 := by dsimp [f,cubic]; compute_degree!
  have dL : L.natDegree≤1 := by dsimp [L,linP]; compute_degree
  have hF : F.coeff 4=1 := by
    change ((slopeP A)^2+cubic A B*(-8*X)).coeff 4=1
    have ex : (slopeP A)^2+cubic A B*(-8*X) = X^4+C (-2*A)*X^2+C (-8*B)*X+C (A^2) := by
      dsimp [slopeP,cubic]; simp only [map_mul,map_pow,map_neg,map_ofNat]; ring
    rw [ex]; simp only [coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
  have id : C 3*f=L+H*X := by dsimp [f,L,H,linP,slopeP,cubic]; simp only [map_mul,map_ofNat]; ring
  have hl : H.coeff 2=3 := by
    dsimp [H,slopeP]; simp only [coeff_ofNat_mul,coeff_X_pow,coeff_C]; norm_num
  have r : resultant H f 2 3 = 4*A^3+27*B^2 := by
    have hh := congrArg (fun g ↦ resultant H g 2 3) id
    rw [resultant_C_mul_right,resultant_add_mul_right _ _ _ _ _ (by simp) dH.le] at hh
    rw [show resultant H L 2 3 = H.coeff 2 ^ 2 * resultant H L 2 1 from
      resultant_add_right_deg _ _ _ _ 2 dL,hl,quadraticLinear] at hh
    linarith
  change resultant F (C 4*f) 4 4=(disc A B)^2
  rw [resultant_C_mul_right,show resultant F f 4 4 = F.coeff 4^1 * resultant F f 4 3 from
    resultant_add_right_deg _ _ _ _ 1 df.le,hF]
  have dx : ((-8*X):ℤ[X]).natDegree ≤ 1 := by compute_degree
  dsimp only [F]; rw [resultant_add_mul_left _ _ _ _ _ (by omega) df.le]
  have ne : H.leadingCoeff^2 ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr (by intro z; simp [z] at dH))
  have powres := resultant_pow_left H f 2 3 ne df.le
  rw [natDegree_pow,dH,show 2*2=4 by decide] at powres
  rw [powres,r]; dsimp [disc]; ring

private lemma dividesDisc {A B u v d : ℤ} (cop : IsCoprime u v)
    (hf : d ∣ shortDoubleNum A B u v) (hg : d ∣ shortDoubleDen A B u v) : d ∣ (disc A B) ^ 2 := by
  -- The first and last cofactors give homogeneous Bézout identities on the two charts.
  have certV : d ∣ disc A B ^ 2 * v^7 := by
    let c : ℤ :=
      4096*A^4*v^3+27648*A*B^2*v^3+3072*A^3*u^2*v+20736*B^2*u^2*v
    let k : ℤ :=
      46656*B^3*v^3+6912*A^3*B*v^3+8640*A*B^2*u*v^2+1280*A^4*u*v^2-768*A^3*u^3-5184*B^2*u^3
    convert dvd_add (dvd_mul_of_dvd_left hf c) (dvd_mul_of_dvd_left hg k) using 1
    dsimp [c,k,disc,shortDoubleNum,shortDoubleDen]; ring
  have certU : d ∣ disc A B ^ 2 * u^7 := by
    let c : ℤ :=
      165888*B^5*v^3+45312*A^3*B^3*v^3+3072*A^6*B*v^3+152064*A*B^4*u*v^2
        +43264*A^4*B^2*u*v^2+3072*A^7*u*v^2-6912*A^2*B^3*u^2*v-1024*A^5*B*u^2*v
        +186624*B^4*u^3+55296*A^3*B^2*u^3+4096*A^6*u^3
    let k : ℤ :=
      -41472*A^2*B^4*v^3-11328*A^5*B^2*v^3-768*A^8*v^3+331776*B^5*u*v^2+94080*A^3*B^3*u*v^2
        +6656*A^6*B*u*v^2+55296*A*B^4*u^2*v+16832*A^4*B^2*u^2*v+1280*A^7*u^2*v
        +1728*A^2*B^3*u^3+256*A^5*B*u^3
    convert dvd_add (dvd_mul_of_dvd_left hf c) (dvd_mul_of_dvd_left hg k) using 1
    dsimp [c,k,disc,shortDoubleNum,shortDoubleDen]; ring
  obtain ⟨x,y,e⟩ := (cop.pow : IsCoprime (u^7) (v^7))
  rw [← mul_one ((disc A B)^2),← e,mul_add]
  apply dvd_add
  · convert dvd_mul_of_dvd_right certU x using 1; ring
  · convert dvd_mul_of_dvd_right certV y using 1; ring

private lemma atPrime {A B u v : ℤ} (cop : IsCoprime u v) (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hs : ¬ (p : ℤ) ^ 2 ∣ disc A B) :
    let f := u^3+A*u*v^2+B*v^3; let h := 3*u^2+A*v^2
    ((p:ℤ) ∣ shortDoubleNum A B u v ∧ (p:ℤ) ∣ shortDoubleDen A B u v ↔
      ¬ (p:ℤ) ∣ v ∧ (p:ℤ) ∣ f ∧ (p:ℤ) ∣ h) ∧
    ¬ ((p:ℤ)^2 ∣ shortDoubleNum A B u v ∧ (p:ℤ)^2 ∣ shortDoubleDen A B u v) := by
  intro f h
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have n4 : ¬ (p:ℤ) ∣ 4 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide) hp
  have iff' : ((p:ℤ) ∣ shortDoubleNum A B u v ∧ (p:ℤ) ∣ shortDoubleDen A B u v) ↔
      ¬(p:ℤ) ∣ v ∧ (p:ℤ) ∣ f ∧ (p:ℤ) ∣ h := by
    constructor
    · rintro ⟨a,b⟩
      have res := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a
      simp only [shortDoubleNum,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_add,
        Int.cast_ofNat] at res
      have vn : ¬(p:ℤ) ∣ v := by
        intro dv; have vz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
        rw [vz] at res; ring_nf at res
        have uz : (u:ZMod p)=0 := by simpa using res
        exact pr.not_isUnit (cop.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp uz) dv)
      have df : (p:ℤ) ∣ f := (pr.dvd_mul.mp b).resolve_left (fun q ↦ (pr.dvd_mul.mp q).elim n4 vn)
      have dh2 : (p:ℤ) ∣ h^2 := by
        convert dvd_add a (dvd_mul_of_dvd_right df (8*u)) using 1; unfold shortDoubleNum; ring
      exact ⟨vn,df,pr.dvd_of_dvd_pow dh2⟩
    · rintro ⟨_,df,dh⟩
      exact ⟨dvd_sub (dh.trans (dvd_pow_self h (by decide))) (dvd_mul_of_dvd_right df _),
        dvd_mul_of_dvd_right df _⟩
  refine ⟨iff',?_⟩; rintro ⟨a,b⟩
  have d := dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)
  obtain ⟨vn,_,dh⟩ := iff'.mp ⟨d.trans a,d.trans b⟩
  have c4v : IsCoprime ((p:ℤ)^2) (4*v) :=
    ((pr.coprime_iff_not_dvd.mpr n4).mul_right (pr.coprime_iff_not_dvd.mpr vn)).pow_left
  have df : (p:ℤ)^2 ∣ f := c4v.dvd_of_dvd_mul_left b
  have DD : (p:ℤ)^2 ∣ (4*A^3+27*B^2)*v^6 := by
    have hhs := pow_dvd_pow_of_dvd dh 2
    have eq : (4*A^3+27*B^2)*v^6=h^2*(4*h-9*u^2)+f*(108*u^3+27*f-54*u*h) := by dsimp [f,h]; ring
    rw [eq]; exact dvd_add (dvd_mul_of_dvd_left hhs _) (dvd_mul_of_dvd_left df _)
  have cc : IsCoprime ((p:ℤ)^2) (v^6) := (pr.coprime_iff_not_dvd.mpr vn).pow
  have z := cc.dvd_of_dvd_mul_right DD
  exact hs (dvd_mul_of_dvd_right z _)

/-- **The duplication resultant is the square of the discriminant of the short elliptic equation.**
The common divisor removed from a primitive numerator and denominator divides this resultant.
At a prime at least five occurring just once in the discriminant, precisely one factor is lost
when the abscissa reduces to a double root of the cubic; otherwise none is lost. The usual
abscissa formula and projective height convention are taken as known.

Source: J. S. Milne, *Elliptic Curves*, second edition, IV, Lemmas 4.1 and 4.4, pp. 121–123,
<https://www.jmilne.org/math/Books/EC2.pdf#page=128>. The exact resultant and local test are
derived here from the two duplication polynomials. -/
public theorem short_duplication_resultant_and_local_cancellation (A B u v : ℤ)
    (cop : IsCoprime u v) :
    let D := (-16:ℤ)*(4*A^3+27*B^2)
    let f := (X^3+C A*X+C B : ℤ[X]); let h := (3*X^2+C A : ℤ[X])
    resultant (h^2+f*(-8*X)) (C 4*f) 4 4 = D^2 ∧
    (Int.gcd (shortDoubleNum A B u v) (shortDoubleDen A B u v) : ℤ) ∣ D^2 ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → (p:ℤ) ∣ D → ¬ (p:ℤ)^2 ∣ D →
      (((p:ℤ) ∣ shortDoubleNum A B u v ∧ (p:ℤ) ∣ shortDoubleDen A B u v) ↔
        ¬(p:ℤ) ∣ v ∧ (p:ℤ) ∣ u^3+A*u*v^2+B*v^3 ∧ (p:ℤ) ∣ 3*u^2+A*v^2) ∧
      ¬ ((p:ℤ)^2 ∣ shortDoubleNum A B u v ∧ (p:ℤ)^2 ∣ shortDoubleDen A B u v) := by
  exact ⟨calcRes A B,dividesDisc cop (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..),
    fun p _ hp _ hs ↦ atPrime cop p hp hs⟩

end
end MetaMathlibExt
