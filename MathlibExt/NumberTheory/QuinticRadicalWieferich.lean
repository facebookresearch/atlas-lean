/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# A missing integer criterion in a quintic radical order

## References

* Keith Conrad, *The ring of integers in a radical extension*, Table 2 and Theorem 5.1(b).
-/

open Polynomial
open scoped IntermediateField
namespace NumberField

/-- **A Wieferich congruence detects a specific missing integer of a quintic radical order.**
Let $t^5=a$ have degree five, with $5$ not dividing $a$. The element $(t-a)^4/5$ is never
in the power order. It is integral precisely for four classes of $a$ modulo $25$.

Source: Keith Conrad, [*The ring of integers in a radical extension*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf), Table 2 and Theorem 5.1(b), pp. 5–6. Sufficiency and nonmembership are specialized from the theorem. Necessity for this particular element is derived here from its norm. -/
public theorem quintic_radical_wieferich_missing_integer_iff {L : Type*} [Field L] [CharZero L]
    (a : ℤ) (t : L) (ha : ¬ 5 ∣ a) (ht : t ^ 5 = a) (ir : Irreducible (X ^ 5 - C (a : ℚ))) :
    let b := (t-a)^4/5
    b ∉ Algebra.adjoin ℤ {t} ∧ (IsIntegral ℤ b ↔ a^4%25=1) ∧
      (a^4%25=1 ↔ a%25=1 ∨ a%25=7 ∨ a%25=18 ∨ a%25=24) := by
  classical
  intro b; let f : ℤ[X] := X^5-C a
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have rf : aeval t f=0 := by simp [f,ht]
  have it : IsIntegral ℤ t := ⟨f,hm,rf⟩
  have iz : Irreducible f :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr (by simpa [f] using ir)
  have qt : minpoly ℚ t=X^5-C (a:ℚ) :=
    (minpoly.eq_of_irreducible_of_monic ir (by simp [ht]) (monic_X_pow_sub_C _ (by decide))).symm
  have residues (z : ℤ) : z^4%25=1 ↔ z%25=1 ∨ z%25=7 ∨ z%25=18 ∨ z%25=24 := by
    have H : ∀ z : ZMod 25, z^4=1 ↔ z=1 ∨ z=7 ∨ z=18 ∨ z=24 := by decide
    have E := H (z:ZMod 25)
    have r (j : ℤ) : z%25=j%25 ↔ (z:ZMod 25)=(j:ZMod 25) := (ZMod.intCast_eq_intCast_iff' ..).symm
    have t := (ZMod.intCast_eq_intCast_iff' (z^4) 1 25).symm
    have r1 := r 1; have r7 := r 7; have r18 := r 18; have r24 := r 24
    norm_num at t r1 r7 r18 r24; rwa [t,r1,r7,r18,r24]
  refine ⟨?_,⟨?_,?_⟩,residues a⟩
  · intro mem; rw [Algebra.adjoin_singleton_eq_range_aeval] at mem; obtain ⟨g,hg⟩ := mem
    have assoc := (minpoly.irreducible it).associated_of_dvd iz
      (minpoly.isIntegrallyClosed_dvd it rf)
    have D : f ∣ (X-C a)^4-5*g := by
      apply assoc.dvd_iff_dvd_left.mp; apply minpoly.isIntegrallyClosed_dvd it
      simp only [map_sub,map_pow,map_mul,aeval_X,aeval_C,map_ofNat]; change aeval t g=b at hg
      rw [hg]; dsimp [b]; ring
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have H := (Polynomial.mapRingHom (Int.castRingHom (ZMod 5))).map_dvd D
    change f.map _ ∣ ((X-C a)^4-5*g).map _ at H
    simp only [f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_X,map_C,
      Polynomial.map_ofNat,show (5:(ZMod 5)[X])=0 from CharP.cast_eq_zero _ 5,
      zero_mul,sub_zero] at H
    have dim : ((X-C ((a:ℤ):ZMod 5))^4).natDegree=4 := by rw [natDegree_pow,natDegree_X_sub_C]
    have I := natDegree_le_of_dvd H
      (ne_zero_of_natDegree_gt (by omega : 0<((X-C (a:ZMod 5))^4).natDegree))
    change (X^5-C (a:ZMod 5)).natDegree ≤ ((X-C (a:ZMod 5))^4).natDegree at I
    rw [natDegree_X_pow_sub_C,dim] at I; omega
  · intro integral
    let d := t-(a:L); let K := ℚ⟮d⟯; let u : K := IntermediateField.AdjoinSimple.gen ℚ d
    have eqd : minpoly ℚ d=(X^5-C (a:ℚ)).comp (X+C (a:ℚ)) := by
      have H := minpoly.add_algebraMap t (-(a:ℚ)); simpa [d,sub_eq_add_neg,qt] using H
    have id : IsIntegral ℚ d := (it.sub (isIntegral_intCast ..)).tower_top
    let pb := IntermediateField.adjoin.powerBasis id
    have ugen : pb.gen=u := IntermediateField.adjoin.powerBasis_gen id
    have mu : minpoly ℚ u=minpoly ℚ d := IntermediateField.minpoly_gen ..
    have dd : pb.dim=5 := by
      rw [IntermediateField.adjoin.powerBasis_dim,eqd,natDegree_comp,
        natDegree_X_pow_sub_C,natDegree_X_add_C]
    have norm : Algebra.norm ℚ u=(a:ℚ)-(a:ℚ)^5 := by
      have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
      rw [ugen,dd,mu,eqd] at H
      simp only [coeff_zero_eq_eval_zero,eval_comp,eval_sub,eval_pow,eval_add,
        eval_X,eval_C,zero_add] at H
      linear_combination H
    let B : K := u^4/5
    have intB : IsIntegral ℤ B := (isIntegral_algebraMap_iff (B := L)).mp (by exact integral)
    obtain ⟨j,hj⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ intB)
    have deg : Module.finrank ℚ K=5 := pb.finrank.trans dd
    have eB : B*5=u^4 := by dsimp [B]; ring
    have H := congrArg (Algebra.norm ℚ) eB
    rw [map_mul,map_pow,norm] at H
    have N : Algebra.norm ℚ (5:K)=5^5 := by
      simpa only [map_ofNat,deg] using Algebra.norm_algebraMap (R := ℚ) (S := K) (5:ℚ)
    change (j:ℚ)=Algebra.norm ℚ B at hj; rw [←hj,N] at H
    have eqI : j*5^5=(a-a^5)^4 := by exact_mod_cast H
    have E := congrArg (Int.castRingHom (ZMod 3125)) eqI
    have check : ∀ x : ZMod 3125, (x-x^5)^4=0 →
        x.val%5=0 ∨ x.val%25∈({1,7,18,24}:Finset ℕ) := by decide +kernel
    have dn : ((a:ZMod 3125)-(a:ZMod 3125)^5)^4=0 := by
      simpa [show (3125:ZMod 3125)=0 by decide,
        show (5:ZMod 3125)^5=0 by decide] using E.symm
    have V := check _ dn; have A := ZMod.val_intCast (n := 3125) a; apply (residues a).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at V; omega
  · intro congr; have dv : 25∣a^5-a := by
      have A : (a:ZMod 25)^4=1 := by simpa using (ZMod.intCast_eq_intCast_iff' (a^4) 1 25).mpr congr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp; push_cast; rw [pow_succ,A]; ring
    obtain ⟨k,hk⟩ := dv
    let d := t-(a:L)
    let S := integralClosure ℤ L; let D : S := ⟨d,it.sub (isIntegral_intCast ..)⟩
    let A : S := -((a:S)*D^3+2*(a:S)^2*D^2+2*(a:S)^3*D+(a:S)^4)
    have link : d*(b-(A:L))= -5*(k:L) := by
      have Aeq : (A:L) = -((a:L)*d^3+2*(a:L)^2*d^2+2*(a:L)^3*d+(a:L)^4) := by push_cast [A,D]; rfl
      rw [Aeq,sub_neg_eq_add]
      change d*(d^4/5+((a:L)*d^3+2*(a:L)^2*d^2+2*(a:L)^3*d+(a:L)^4))= -5*(k:L)
      dsimp [d]; have K : (a:L)^5-a=25*k := by exact_mod_cast hk
      linear_combination ht/5-K/5
    let P : S[X] := X*(X-C A)^4-C (125*(k:S)^4)
    have ii : IsIntegral S b := ⟨P,by dsimp [P]; monicity!,by
      have H := congrArg (·^4) link
      change aeval b P=0; simp only [P,map_sub,map_mul,map_pow,aeval_X,aeval_C]
      change b*(b-(A:L))^4-125*(k:L)^4=0
      dsimp only [b,d] at H ⊢; linear_combination H/5⟩
    exact isIntegral_trans b ii

end NumberField
