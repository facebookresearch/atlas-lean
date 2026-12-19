/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicThirtySeven
open Polynomial NumberField Module
open scoped Matrix

private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3-37
/-- The cubic field obtained by adjoining a cube root of thirty-seven. -/
public abbrev K := AdjoinRoot (X^3-37 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) := by
  let p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) (pol ℤ) (mon ℤ)
  simp only [pol,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have hdeg : (X^3-37 : (ZMod 7)[X]).natDegree=3 := deg _
    rw [hdeg]; decide
  · intro x; simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_ofNat]
    exact (by decide +kernel : ∀ z : ZMod 7,z^3-37≠0) x
@[expose] public local instance irreducible37 : Fact (Irreducible (X^3-37 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance field37 : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3-37 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : K := AdjoinRoot.root _
private lemma cube : t^3=37 := by
  have h := AdjoinRoot.mk_self (f:=pol ℚ); change AdjoinRoot.mk (pol ℚ) (X^3-37)=0 at h
  rw [map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X,sub_eq_zero] at h; exact h
private lemma intT : IsIntegral ℤ t := ⟨pol ℤ,mon ℤ,by simp [pol,cube]⟩
private noncomputable def b : K := (1+t+t^2)/3
private lemma eq1 : t*b=b+12 := by unfold b; linear_combination cube/3
private lemma eq2 : b*b=b+8+4*t := by unfold b; linear_combination (t+2)/9*cube
private lemma minB : b^3=b^2+12*b+48 := by
  calc b^3=b*(b*b) := by ring
       _ = _ := by rw [eq2]; linear_combination 4*eq1
private lemma intB : IsIntegral ℤ b := by
  refine ⟨X^3-X^2-12*X-48,?_,?_⟩
  · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
  · change aeval b (X^3-X^2-12*X-48 : ℤ[X])=0
    simp only [map_sub,map_pow,map_mul,map_ofNat,aeval_X]; linear_combination minB
private noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis' (mon ℚ)
private noncomputable def bas : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr (deg ℚ))
private lemma basE (i : Fin 3) : bas i=t^i.val := by
  rw [bas,Basis.reindex_apply,pb.basis_eq_pow]; rfl
private def Xv (a b c : ℚ) : Fin 3 → ℚ := ![a,b,c]
private noncomputable def val (a b c : ℚ) : K := (a:K)+b*t+c*t^2
private lemma evalE (a b c : ℚ) : bas.equivFun.symm (Xv a b c)=val a b c := by
  rw [Basis.equivFun_symm_apply,Fin.sum_univ_three]; simp [basE,Xv,val,Algebra.smul_def]
private lemma coord (a b c : ℚ) : bas.equivFun (val a b c)=Xv a b c := by
  rw [←evalE,LinearEquiv.apply_symm_apply]
private lemma cover (x : K) : ∃ a b c : ℚ,x=val a b c := by
  let v := bas.equivFun x; use v 0,v 1,v 2; apply bas.equivFun.injective
  rw [coord]; funext i; fin_cases i <;> rfl
private lemma vt (a b c : ℚ) : val a b c*t=val (37*c) a b := by
  unfold val; push_cast; linear_combination (c:K)*cube
private lemma vt2 (a b c : ℚ) : val a b c*t^2=val (37*b) (37*c) a := by rw [sq,←mul_assoc,vt,vt]
private lemma mat (a b c : ℚ) : Algebra.leftMulMatrix bas (val a b c)=
    !![a,37*c,37*b;b,a,37*c;c,b,a] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,basE]; change bas.equivFun (_*t^j.val) i=_
  fin_cases j <;> simp only [pow_zero,pow_one,mul_one,vt,vt2,coord] <;> fin_cases i <;> rfl
private lemma tr (a b c : ℚ) : Algebra.trace ℚ K (val a b c)=3*a := by
  rw [Algebra.trace_eq_matrix_trace bas,mat,Matrix.trace,Fin.sum_univ_three]; change a+a+a=_; ring
private lemma norm (a b c : ℚ) : Algebra.norm ℚ (val a b c)=a^3+37*b^3+1369*c^3-111*a*b*c := by
  rw [Algebra.norm_eq_matrix_det bas,mat,Matrix.det_fin_three]; simp; ring
private lemma trZ (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ,Algebra.trace ℚ K v=a :=
  ⟨Algebra.trace ℤ (𝓞 K) (⟨v,h⟩:𝓞 K),(Algebra.coe_trace_int (⟨v,h⟩:𝓞 K)).symm⟩
private lemma nZ (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ,Algebra.norm ℚ v=a :=
  ⟨Algebra.norm ℤ (⟨v,h⟩:𝓞 K),(Algebra.coe_norm_int (⟨v,h⟩:𝓞 K)).symm⟩
private lemma third (x : K) (h : IsIntegral ℤ x) : ∃ a b c : ℤ,x=val (a/3) (b/3) (c/3) := by
  obtain ⟨a,b,c,rfl⟩ := cover x
  obtain ⟨A,u⟩ := trZ _ h; obtain ⟨C,v⟩ := trZ _ (h.mul intT)
  obtain ⟨B,w⟩ := trZ _ (h.mul (intT.pow 2))
  rw [tr] at u; rw [vt,tr] at v; rw [vt2,tr] at w
  obtain ⟨N,z⟩ := nZ _ h; rw [norm] at z
  have e : (37*A)^3+37*B^3+1369*C^3-111*(37*A)*B*C=111^3*N := by
    apply Int.cast_injective (α:=ℚ); push_cast; rw [←u,←v,←w,←z]; ring
  have dvB : (37:ℤ)∣B := by
    apply (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (37:ℤ)).dvd_of_dvd_pow (n:=3)
    use 999*N-37*A^3-C^3+3*A*B*C; linarith only [e]
  obtain ⟨j,hj⟩ := dvB
  have dvC : (37:ℤ)∣C := by
    apply (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (37:ℤ)).dvd_of_dvd_pow (n:=3)
    subst B; use 27*N-A^3-37*j^3+3*A*j*C; linarith only [e]
  obtain ⟨k,hk⟩ := dvC; use A,j,k
  congr 1 <;> push_cast [hj,hk] at u v w ⊢ <;> linarith

private lemma mulVal (a c e d f g : ℚ) : val a c e*val d f g=
    val (a*d+37*(c*g+e*f)) (a*f+c*d+37*e*g) (a*g+c*f+e*d) := by
  unfold val; push_cast
  linear_combination ((e:K)*g*t+(c:K)*g+(e:K)*f)*cube
private noncomputable def w (a c e : ℤ) : K := a+c*t+e*b
private lemma intW (a c e : ℤ) : IsIntegral ℤ (w a c e) :=
  ((isIntegral_intCast a).add ((isIntegral_intCast c).mul intT)).add
    ((isIntegral_intCast e).mul intB)
private lemma full (x : K) : IsIntegral ℤ x ↔ ∃ a c e : ℤ,x=w a c e := by
  constructor
  · intro h; obtain ⟨A,B,C,rfl⟩ := third x h
    obtain ⟨n,hn⟩ := trZ _ (h.mul intB); obtain ⟨m,hm⟩ := trZ _ (h.mul h)
    have be : b=val (1/3) (1/3) (1/3) := by unfold b val; push_cast; ring
    rw [be,mulVal,tr] at hn; rw [mulVal,tr] at hm
    have e : A+37*(B+C)=3*n := by apply Int.cast_injective (α:=ℚ); push_cast; linarith only [hn]
    have f : A^2+74*B*C=3*m := by apply Int.cast_injective (α:=ℚ); push_cast; linarith only [hm]
    have sig : ∀ a b c : ZMod 3,a+37*(b+c)=0 → a^2+74*b*c=0 → a=c ∧ b=c := by decide +kernel
    obtain ⟨v,j⟩ := sig A B C
      (by simpa [map_ofNat,show (3:ZMod 3)=0 by decide] using
        congrArg (Int.castRingHom (ZMod 3)) e)
      (by simpa [map_ofNat,show (3:ZMod 3)=0 by decide] using
        congrArg (Int.castRingHom (ZMod 3)) f)
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A-C) 3).mp
      (by rw [Int.cast_sub,v,sub_self])
    obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (B-C) 3).mp
      (by rw [Int.cast_sub,j,sub_self])
    use a,d,C; unfold w val b; push_cast
    have E : (A:K)-C=3*a := by exact_mod_cast ha
    have F : (B:K)-C=3*d := by exact_mod_cast hd
    linear_combination E/3+t*F/3
  · rintro ⟨a,c,e,rfl⟩; exact intW ..
private abbrev O := 𝓞 K
private abbrev V := Fin 3 → ℤ
private noncomputable def elem (v : V) : O := ⟨w (v 0) (v 1) (v 2),intW ..⟩
private lemma inj : Function.Injective elem := by
  intro x y h
  have E (z : V) : (elem z).val=val ((z 0:ℚ)+z 2/3) ((z 1:ℚ)+z 2/3) (z 2/3) := by
    change w _ _ _=_; unfold w b val; push_cast; ring
  have e := congrArg (fun z : O => bas.equivFun z.val) h; rw [E,E,coord,coord] at e
  have e₀ := congrFun e 0; have e₁ := congrFun e 1; have e₂ := congrFun e 2
  change (x 2:ℚ)/3=y 2/3 at e₂; change (x 0:ℚ)+x 2/3=y 0+y 2/3 at e₀
  change (x 1:ℚ)+x 2/3=y 1+y 2/3 at e₁
  funext i; fin_cases i
  · change x 0=y 0; apply Int.cast_injective (α:=ℚ); linarith only [e₀,e₂]
  · change x 1=y 1; apply Int.cast_injective (α:=ℚ); linarith only [e₁,e₂]
  · change x 2=y 2; apply Int.cast_injective (α:=ℚ); linarith only [e₂]
private noncomputable def co : O ≃ V := (Equiv.ofBijective elem ⟨inj,by
  intro z; obtain ⟨a,c,e,H⟩ := (full z.val).mp z.property
  exact ⟨![a,c,e],Subtype.ext H.symm⟩⟩).symm
private lemma ce (x : V) : co (elem x)=x := co.apply_symm_apply x
private lemma ec (x : O) : elem (co x)=x := co.symm_apply_apply x
private lemma ex (x : O) : ∃ v,elem v=x := ⟨_,ec x⟩
private lemma addE (x y : V) : elem (x+y)=elem x+elem y := by
  apply Subtype.ext; change w _ _ _=w _ _ _+w _ _ _; simp [w]; ring
private lemma subE (x y : V) : elem (x-y)=elem x-elem y := by
  apply Subtype.ext; change w _ _ _=w _ _ _-w _ _ _; simp [w]; ring
private def mulV (x y : V) : V :=
  ![x 0*y 0-x 1*y 1+12*(x 1*y 2+x 2*y 1)+8*x 2*y 2,
    x 0*y 1+x 1*y 0-x 1*y 1+4*x 2*y 2,
    x 0*y 2+x 2*y 0+3*x 1*y 1+x 1*y 2+x 2*y 1+x 2*y 2]
private lemma mulE (x y : V) : elem x*elem y=elem (mulV x y) := by
  apply Subtype.ext; change w _ _ _*w _ _ _=w _ _ _
  simp only [w, Fin.isValue, mulV, Matrix.cons_val_zero, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Matrix.cons_val_one, Matrix.cons_val]
  have t2 : t^2=3*b-1-t := by unfold b; ring
  linear_combination ((x 1:K)*y 1)*t2+((x 1:K)*y 2+(x 2:K)*y 1)*eq1+((x 2:K)*y 2)*eq2
private noncomputable def tO : O := ⟨t,intT⟩
private noncomputable def bO : O := ⟨b,intB⟩
private lemma elemE (a c e : ℤ) : elem ![a,c,e]=(a:O)+c*tO+e*bO := rfl
private lemma reprO (x : O) : x=(co x 0:O)+co x 1*tO+co x 2*bO := (ec x).symm
private noncomputable def coordZ : O ≃+ V where
  toFun := co
  invFun := elem
  left_inv := ec
  right_inv := ce
  map_add' x y := by obtain ⟨a,rfl⟩ := ex x; obtain ⟨c,rfl⟩ := ex y; rw [←addE,ce,ce,ce]
private noncomputable def basisZ := Basis.ofEquivFun coordZ.toIntLinearEquiv
private lemma discr : NumberField.discr K= -4107 := by
  rw [←NumberField.discr_eq_discr K basisZ,Algebra.discr_def]
  have H (a c e : ℤ) : Algebra.trace ℤ O ((a:O)+c*tO+e*bO)=3*a+e := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_trace_int]
    have e' : (((a:O)+c*tO+e*bO:O):K)=val ((a:ℚ)+e/3) (c+e/3) (e/3) := by
      change w _ _ _=_; unfold w b val; push_cast; ring
    rw [e',tr]; push_cast; ring
  have V (x y : V) : Algebra.trace ℤ O (elem x*elem y)=3*mulV x y 0+mulV x y 2 := by
    rw [mulE]; exact H ..
  have e (i : Fin 3) : basisZ i=elem (Pi.single i 1) := by rw [basisZ,Basis.coe_ofEquivFun]; rfl
  have mat : Algebra.traceMatrix ℤ basisZ=!![3,0,1;0,0,37;1,37,25] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,e,e,V]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [mat]; decide +kernel
private noncomputable def φ (i : Bool) : O →+* ZMod 3 where
  toFun z := co z 0+co z 1+(if i then (co z 2:ZMod 3) else 0)
  map_one' := by have e : (1:O)=elem ![1,0,0] := by rw [elemE]; simp
                 rw [e,ce]; cases i <;> decide +kernel
  map_zero' := by have e : (0:O)=elem ![0,0,0] := by rw [elemE]; simp
                  rw [e,ce]; cases i <;> decide +kernel
  map_add' x y := by obtain ⟨a,rfl⟩ := ex x; obtain ⟨c,rfl⟩ := ex y
                     rw [←addE,ce,ce,ce]; cases i <;> simp <;> ring
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := ex x; obtain ⟨c,rfl⟩ := ex y; rw [mulE,ce,ce,ce]
    have test : ∀ (i : Bool) (A B C D E F : ZMod 3),
        (A*D-B*E+12*(B*F+C*E)+8*C*F)+(A*E+B*D-B*E+4*C*F)+
          (if i then A*F+C*D+3*B*E+B*F+C*E+C*F else 0)=
          (A+B+(if i then C else 0))*(D+E+(if i then F else 0)) := by decide +kernel
    simpa [mulV] using test i (a 0) (a 1) (a 2) (c 0) (c 1) (c 2)
private lemma evE (i : Bool) (v : V) : φ i (elem v)=v 0+v 1+(if i then (v 2:ZMod 3) else 0) := by
  change ((co (elem v) 0:ℤ):ZMod 3)+co (elem v) 1+(if i then (co (elem v) 2:ZMod 3) else 0)=_
  rw [ce]
private lemma rootVals : (∀ i,φ i tO=1) ∧ φ false bO=0 ∧ φ true bO=1 := by
  have T : tO=elem ![0,1,0] := by rw [elemE]; simp
  have B : bO=elem ![0,0,1] := by rw [elemE]; simp
  rw [T,B]; simp only [evE]; decide +kernel
private noncomputable def joint := (φ false).prod (φ true)
private lemma onto : Function.Surjective joint := by
  rintro ⟨a,c⟩; use (a.val:O)+((c-a).val:O)*bO
  apply Prod.ext <;> simp [joint,RingHom.prod_apply,rootVals]
private noncomputable def R := Subring.closure ({tO}:Set O)
private lemma rtest (v : V) : elem v∈R ↔ (3:ℤ)∣v 2 := by
  let f := RingHom.eqLocus (φ false) (φ true)
  have le : R≤f := by
    apply Subring.closure_le.mpr; intro x hx; obtain rfl : x=tO := hx
    exact (rootVals.1 _).trans (rootVals.1 _).symm
  constructor
  · intro h; have eq : φ false (elem v)=φ true (elem v) := le h
    rw [evE,evE] at eq; apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa using eq.symm
  · rintro ⟨j,hj⟩; have h : tO∈R := Subring.subset_closure (Set.mem_singleton _)
    have eq : (3:O)*bO=1+tO+tO^2 := by apply Subtype.ext; change 3*b=1+t+t^2; unfold b; ring
    have E : elem v=(v 0:O)+v 1*tO+j*(1+tO+tO^2) := by
      change (v 0:O)+v 1*tO+v 2*bO=_; rw [hj,←eq]; push_cast; ring
    rw [E]; exact R.add_mem (R.add_mem (intCast_mem _ _) (R.mul_mem (intCast_mem _ _) h))
      (R.mul_mem (intCast_mem _ _) (R.add_mem (R.add_mem R.one_mem h) (R.pow_mem h 2)))

private lemma equalize (x : O) : x∈R ↔ φ false x=φ true x := by
  obtain ⟨z,rfl⟩ := ex x; rw [rtest,evE,evE]
  simp only [Bool.false_eq_true,ite_false,add_zero,ite_true,left_eq_add]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z 2) 3).symm
private noncomputable def J := RingHom.ker joint
private noncomputable def P (i : Bool) := RingHom.ker (φ i)
private lemma jointE (x : O) : x∈J ↔ φ false x=0 ∧ φ true x=0 := Prod.ext_iff
private lemma conductor (x : O) : (∀ y : O,x*y∈R) ↔ x∈J := by
  rw [jointE]; constructor
  · intro h; have a := (equalize _).mp (h 1); have c := (equalize _).mp (h bO)
    simp only [mul_one] at a; simp only [map_mul,rootVals.2.1,rootVals.2.2,mul_zero,mul_one] at c
    exact ⟨a.trans c.symm,c.symm⟩
  · rintro ⟨a,c⟩ y; apply (equalize _).mpr; simp [a,c]
private lemma ontoφ (i : Bool) : Function.Surjective (φ i) := by
  intro x; obtain ⟨v,rfl⟩ := ZMod.intCast_surjective x; exact ⟨v,map_intCast _ _⟩
private lemma distinct : P false≠P true := by
  intro e; have h : bO∈P false := rootVals.2.1
  rw [e] at h; change φ true bO=0 at h; rw [rootVals.2.2] at h; contradiction
private lemma primeP (i) : (P i).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (ontoφ i)
private lemma normP (i) : (P i).absNorm=3 := by
  rw [P,Ideal.absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ontoφ i)).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]
private lemma mult : P false*P true=J := by
  have cop := (primeP false).coprime_of_ne (primeP true) distinct
  rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr cop)]
  ext x; exact (jointE x).symm
private lemma inJ : (3:O)∈J ∧ tO-1∈J := by
  simp only [jointE,map_ofNat,map_sub,map_one,rootVals.1,sub_self]; decide +kernel
private lemma jspan : J=Ideal.span {(3:O),tO-1} := by
  let I := Ideal.span {(3:O),tO-1}; apply le_antisymm
  · intro x hx; obtain ⟨v,rfl⟩ := ex x; obtain ⟨a,b⟩ := (jointE _).mp hx
    rw [evE] at a b; simp only [Bool.false_eq_true,ite_false,add_zero,ite_true] at a b
    obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0+v 1) 3).mp (by push_cast; exact a)
    obtain ⟨e,he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 2) 3).mp (by simpa [a] using b)
    have E : elem v=(d+e*bO)*3+v 1*(tO-1) := by
      change (v 0:O)+v 1*tO+v 2*bO=_; rw [he]; push_cast
      have h : (v 0:O)+v 1=3*d := by exact_mod_cast hd
      linear_combination h
    rw [E]; exact I.add_mem (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert ..)))
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · apply Ideal.span_le.mpr; rintro y (h|h)
    · exact h ▸ inJ.1
    · exact (show y=tO-1 from h) ▸ inJ.2
private lemma three : P false^2*P true=Ideal.span {(3:O)} := by
  rw [sq,mul_assoc,mult]; let I := Ideal.span {(3:O)}
  have le : P false*J≤I := by
    apply Ideal.mul_le.mpr; intro x hx y hy
    rw [jspan] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with e|e
      · rw [e]; exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
      · obtain rfl : z=tO-1 := e; obtain ⟨v,rfl⟩ := ex x
        change φ false (elem v)=0 at hx; rw [evE] at hx
        obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0+v 1) 3).mp (by simpa using hx)
        apply Ideal.mem_span_singleton.mpr
        use elem ![-k+4*v 2,k-v 1,v 1]; apply Subtype.ext
        change w _ _ _*(t-1)=3*w _ _ _; unfold w
        simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_add, Int.cast_neg,
          Int.cast_mul, Int.cast_ofNat,
    Matrix.cons_val_one, Int.cast_sub, Matrix.cons_val]
        have a : (v 0:K)+v 1=3*k := by exact_mod_cast hk
        have t2 : t^2=3*b-1-t := by unfold b; ring
        linear_combination (v 1:K)*t2+(v 2:K)*eq1+(t-1)*a
    | zero => simp
    | add u v _ _ a b => rw [mul_add]; exact I.add_mem a b
    | smul a z _ h => rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left a h
  have N : I.absNorm=27 := by rw [show I=Ideal.span {((3:ℕ):O)} from rfl,Ideal.absNorm_span_natCast,
    Module.finrank_eq_card_basis basisZ]; decide
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr le
  have e := congrArg Ideal.absNorm hL; rw [←mult,map_mul,map_mul,map_mul,normP,normP,N] at e
  have top := Ideal.absNorm_eq_one_iff.mp (show L.absNorm=1 by omega)
  exact hL.trans (top ▸ Ideal.mul_top _)
private lemma rIdx : R.toAddSubgroup.index=3 := by
  let f : O →+ ZMod 3 := (φ true).toAddMonoidHom-(φ false).toAddMonoidHom
  have e : R.toAddSubgroup=f.ker := by
    ext x; exact (equalize x).trans (by change _ ↔ φ true x-φ false x=0; rw [sub_eq_zero,eq_comm])
  have onto : Function.Surjective f := by
    intro z; obtain ⟨x,h⟩ := onto (0,z); use x
    change φ true x-φ false x=z
    rw [show φ true x=z from congrArg Prod.snd h,show φ false x=0 from congrArg Prod.fst h,sub_zero]
  rw [e,AddSubgroup.index_ker,f.range_eq_top_of_surjective onto,
    AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]
private noncomputable def rt : R := ⟨tO,Subring.subset_closure (Set.mem_singleton _)⟩
private lemma restricted : J.comap R.subtype=Ideal.span {(3:R),rt-1} := by
  let I := Ideal.span {(3:R),rt-1}; apply le_antisymm
  · intro z hz; obtain ⟨v,eq⟩ := ex z.val
    obtain ⟨k,hk⟩ := (rtest v).mp (eq ▸ z.property)
    have E : z.val=((v 0+k):ℤ)+(v 1+k:ℤ)*tO+k*tO^2 := by
      rw [←eq]; apply Subtype.ext; change w _ _ _=_; unfold w b; rw [hk]; push_cast
      change _=(((v 0:K)+k)+((v 1:K)+k)*t+k*t^2); ring
    have H := (jointE z.val).mp (show z.val∈J from hz)
    have sum : (3:ℤ)∣v 0+v 1+3*k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      have e := H.1; rw [E] at e
      simp only [map_add,map_mul,map_intCast,map_pow,rootVals.1,one_pow,mul_one] at e
      push_cast at e ⊢; linear_combination e)
    obtain ⟨a,ha⟩ := sum
    have e : z=(a:R)*3+(rt-1)*((v 1+k:ℤ)+k*(rt+1)) := by
      apply Subtype.ext; change z.val=(a:O)*3+(tO-1)*((v 1+k:ℤ)+k*(tO+1)); rw [E]; push_cast
      have h : (v 0:O)+v 1+3*k=3*a := by exact_mod_cast ha
      linear_combination h
    rw [e]; exact I.add_mem (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert ..)))
      (I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · apply Ideal.span_le.mpr; rintro x (e|e)
    · rw [e]; exact inJ.1
    · obtain rfl : x=rt-1 := e; exact inJ.2

private lemma residueR : Nonempty ((R ⧸ J.comap R.subtype) ≃+* ZMod 3) := by
  let f := (φ false).comp R.subtype
  have sur : Function.Surjective f := by
    intro a; obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a; exact ⟨k,map_intCast f _⟩
  have e : J.comap R.subtype=RingHom.ker f := by
    ext x; change x.val∈J ↔ φ false x.val=0
    rw [jointE,←(equalize _).mp x.property,and_self]
  rw [e]; exact ⟨RingHom.quotientKerEquivOfSurjective sur⟩
private lemma extend : (J.comap R.subtype).map R.subtype=J := by
  rw [restricted,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,jspan]; rfl
private lemma inOrder (a c e : ℤ) : (a:O)+c*tO+e*tO^2∈J ↔ (3:ℤ)∣a+c+e := by
  rw [jointE]; simp only [map_add,map_mul,map_pow,map_intCast,rootVals.1,one_pow,mul_one,and_self]
  simpa only [Int.cast_add,Nat.cast_ofNat] using ZMod.intCast_zmod_eq_zero_iff_dvd (a+c+e) 3

end CubicThirtySeven

open CubicThirtySeven NumberField AdjoinRoot Module
attribute [local instance] CubicThirtySeven.irreducible37 CubicThirtySeven.field37

/-- **The conductor and the two primes over three in the pure cubic of thirty-seven.**
Write t³=37 and b=(1+t+t²)/3. The integral basis 1,t,b gives field discriminant −4107 and
index three for ℤ[t]. The conductor consists of the elements a+ct+et² with a+c+e divisible
by three; in the power order it is generated by 3 and t−1. Modulo the conductor the power
order is the diagonal copy of the three-element field in the product of two copies. Both
residue maps send t to one. If P₀ and P₁ denote their kernels according as b maps to zero
or one, the extended conductor is P₀P₁, while the ideal generated by three is P₀²P₁.

Source: P. Stevenhagen, *Number Rings*, [Exercise 29, p. 40 and Exercise 26, p. 51](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=51).
The oriented prime factorization and residue maps refine the requested conductor calculation. -/
public theorem the_conductor_and_the_two_primes_over_three_in_the_pure_cubic_of_thirty_seven :
    let O := 𝓞 K
    ∃ t b : O,t.val=AdjoinRoot.root (Polynomial.X^3-37 : Polynomial ℚ) ∧ t^3=37 ∧
    3*b=1+t+t^2 ∧ (∃ B : Basis (Fin 3) ℤ O,∀ i,B i=(![1,t,b]:Fin 3 → O) i) ∧
    NumberField.discr K= -4107 ∧
    let R := Subring.closure ({t}:Set O)
    ∃ T : R,T.val=t ∧ ∃ f g : O →+* ZMod 3,
      f t=1 ∧ g t=1 ∧ f b=0 ∧ g b=1 ∧ Function.Surjective (f.prod g) ∧
      let J := RingHom.ker (f.prod g); let P₀ := RingHom.ker f; let P₁ := RingHom.ker g
      R.toAddSubgroup.index=3 ∧ (∀ z,z∈R ↔ f z=g z) ∧ (∀ z,(∀ y,z*y∈R) ↔ z∈J) ∧
      (∀ a c e : ℤ,(a:O)+c*t+e*t^2∈J ↔ (3:ℤ)∣a+c+e) ∧ J.comap R.subtype=Ideal.span {3,T-1} ∧
      (J.comap R.subtype).map R.subtype=J ∧ Nonempty ((R ⧸ J.comap R.subtype) ≃+* ZMod 3) ∧
      Nonempty ((O ⧸ J) ≃+* (ZMod 3 × ZMod 3)) ∧ P₀≠P₁ ∧ P₀.IsMaximal ∧ P₁.IsMaximal ∧
      Ideal.absNorm P₀=3 ∧ Ideal.absNorm P₁=3 ∧ P₀*P₁=J ∧ P₀^2*P₁=Ideal.span {(3:O)} := by
  have B (i : Fin 3) : basisZ i=(![1,tO,bO]:Fin 3 → O) i := by
    rw [basisZ,Basis.coe_ofEquivFun]; change elem (Pi.single i 1)=_
    apply Subtype.ext; fin_cases i <;> simp [elem,w,tO,bO]; rfl
  refine ⟨tO,bO,rfl,Subtype.ext cube,?_,⟨basisZ,B⟩,discr,rt,rfl,φ false,φ true,
    rootVals.1 _,rootVals.1 _,rootVals.2.1,rootVals.2.2,onto,rIdx,equalize,conductor,inOrder,
    restricted,extend,residueR,⟨RingHom.quotientKerEquivOfSurjective onto⟩,distinct,
    primeP false,primeP true,normP false,normP true,mult,three⟩
  apply Subtype.ext; change 3*CubicThirtySeven.b=1+CubicThirtySeven.t+CubicThirtySeven.t^2
  unfold CubicThirtySeven.b; ring

end MetaMathlibExt
