/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Three cubic fields of equal discriminant -/

namespace MetaMathlibExt
open Polynomial Ideal Finset
private abbrev red (p : ℕ) := Int.castRingHom (ZMod p)
private lemma mapmk {p : ℕ} (f g : ℤ[X]) (q : (ZMod p)[X]) (h : q ∣ f.map (red p)) :
    AdjoinRoot.map (red p) f q h (AdjoinRoot.mk f g)=AdjoinRoot.mk q (g.map (red p)) := by
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,← Polynomial.eval₂_map,← AdjoinRoot.aeval_eq]
  rfl
private lemma residual {p : ℕ} {h : ℤ[X]} (eq : h.map (red p) = 0) : C (p:ℤ) ∣ h := by
  rw [C_dvd_iff_dvd_coeff]; intro i; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa only [coeff_map,coeff_zero,red,Int.coe_castRingHom] using
    congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) eq
private noncomputable def reduce (f : ℤ[X]) (p : ℕ) :
    (AdjoinRoot f ⧸ span {(p:AdjoinRoot f)}) ≃+* AdjoinRoot (f.map (red p)) := by
  let h := f.map (red p); let e := AdjoinRoot.map (red p) f h dvd_rfl
  have sur : Function.Surjective e := by
    intro y; obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨g,rfl⟩ := Polynomial.map_surjective (red p) (ZMod.intCast_surjective (n:=p)) b
    exact ⟨_,mapmk ..⟩
  refine (quotEquivOfEq (I:=span {(p:AdjoinRoot f)}) (J:=RingHom.ker e) ?_).trans
    (RingHom.quotientKerEquivOfSurjective sur)
  apply le_antisymm ((span_singleton_le_iff_mem _).mpr ?_) ?_
  · change e p=0; rw [map_natCast,← map_natCast (AdjoinRoot.of h) p,ZMod.natCast_self,map_zero]
  · intro z K; obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
    change AdjoinRoot.map _ _ _ _ _=0 at K; rw [mapmk,AdjoinRoot.mk_eq_zero] at K
    obtain ⟨b,B⟩ := K; obtain ⟨c,rfl⟩ := Polynomial.map_surjective (red p)
      (ZMod.intCast_surjective (n:=p)) b
    have V : (g-f*c).map (red p)=0 := by rw [Polynomial.map_sub,Polynomial.map_mul,B,sub_self]
    obtain ⟨v,A⟩ := residual V; have E := congrArg (AdjoinRoot.mk f) A
    rw [map_sub,map_mul,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero,AdjoinRoot.mk_C,
      map_natCast] at E
    exact mem_span_singleton.mpr ⟨_,E⟩
private def A : Fin 3 → ℤ := ![18,36,54]
private def B : Fin 3 → ℤ := ![6,78,150]
private noncomputable def poly (i : Fin 3) : ℤ[X] := X^3-C (A i)*X-C (B i)
private abbrev R (i : Fin 3) := AdjoinRoot (poly i)
private abbrev Res (i : Fin 3) (p : ℕ) := R i ⧸ span {(p:R i)}
private lemma equation (i) : let t := AdjoinRoot.root (poly i); t^3=(A i:R i)*t+B i := by
  have H := AdjoinRoot.mk_self (f:=poly i)
  change AdjoinRoot.mk (poly i) (X^3-C (A i)*X-C (B i))=0 at H
  rw [map_sub,map_sub,map_pow,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C,AdjoinRoot.mk_C] at H
  simp only [eq_intCast] at H; linear_combination H
private noncomputable def basis (i : Fin 3) : Module.Basis (Fin 3) ℤ (R i) :=
  ((AdjoinRoot.powerBasis' (show (poly i).Monic by dsimp [poly]; monicity!)).basis).reindex
    (finCongr (show (poly i).natDegree=3 by dsimp [poly]; compute_degree!))
private lemma bas (i : Fin 3) (j : Fin 3) : basis i j=AdjoinRoot.root (poly i)^j.val := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl
private lemma discr (i : Fin 3) : Algebra.discr ℤ (basis i)=22356 := by
  let t := AdjoinRoot.root (poly i); let a := A i; let b := B i; have T := equation i
  change t^3=(a:R i)*t+b at T
  have tr (x y z : ℤ) : Algebra.trace ℤ (R i) (x+y*t+z*t^2)=3*x+2*a*z := by
    let V : Matrix (Fin 3) (Fin 3) ℤ := !![x,b*z,b*y;y,x+a*z,a*y+b*z;z,y,x+a*z]
    have H (j : Fin 3) : (x+y*t+z*t^2)*basis i j = V 0 j • basis i 0 +
        V 1 j • basis i 1 + V 2 j • basis i 2 := by
      simp only [bas,zsmul_eq_mul]; change (_)*t^j.val=_
      fin_cases j <;> dsimp [V] <;> push_cast <;> dsimp only [t] at T ⊢
      · ring
      · linear_combination (z:R i)*T
      · linear_combination ((y:R i)+z*AdjoinRoot.root (poly i))*T
    have M : Algebra.leftMulMatrix (basis i) (x+y*t+z*t^2)=V := by
      ext j k; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; simp only [map_add,map_smul,
        Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self]
      fin_cases j <;> simp
    rw [Algebra.trace_eq_matrix_trace (basis i),M,Matrix.trace_fin_three]
    change x+(x+a*z)+(x+a*z)=_; ring
  have T0 : Algebra.trace ℤ (R i) 1=3 := by simpa using tr 1 0 0
  have T1 : Algebra.trace ℤ (R i) t=0 := by simpa using tr 0 1 0
  have T2 : Algebra.trace ℤ (R i) (t^2)=2*a := by simpa using tr 0 0 1
  have T3 : Algebra.trace ℤ (R i) (t^3)=3*b := by
    rw [T]; convert tr b a 0 using 1 <;> simp [add_comm]
  have T4 : Algebra.trace ℤ (R i) (t^4)=2*a*a := by
    have E : t^4=(0:ℤ)+(b:R i)*t+a*t^2 := by linear_combination t*T
    rw [E]; simpa using tr 0 b a
  have T1' : Algebra.trace ℤ (R i) (t^1)=0 := by simpa using T1
  have M : Algebra.traceMatrix ℤ (basis i)=!![3,0,2*a;0,2*a,3*b;2*a,3*b,2*a*a] := by
    ext j k; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,bas,bas,← pow_add]
    fin_cases j <;> fin_cases k <;> dsimp only [t] at T0 T1 T2 T3 T4 <;>
      first | exact T0 | exact T1' | exact T2 | exact T3 | exact T4
  rw [Algebra.discr_def,M,Matrix.det_fin_three]; fin_cases i <;> decide +kernel
private lemma inert (i : Fin 3) (p : ℕ) [Fact p.Prime]
    (h : ∀ x : ZMod p, x^3-(A i)*x-(B i)≠0) : IsField (Res i p) := by
  let q := (poly i).map (red p)
  have deg : q.natDegree=3 := by dsimp [q,poly]; simp only [Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_mul,Polynomial.map_C]; compute_degree!
  let _ : Fact (Irreducible q) :=
    ⟨irreducible_of_degree_le_three_of_not_isRoot (p:=q) (by rw [deg]; decide) (by
    intro x; simpa [q,poly,IsRoot] using h x)⟩
  exact (reduce (poly i) p).toMulEquiv.isField (Field.toIsField _)
private lemma split (i : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 3 → ZMod p)
    (inj : Function.Injective v)
    (E : (poly i).map (red p) = ∏ j, (X - C (v j))) : Nonempty (Res i p ≃+* (Fin 3 → ZMod p)) := by
  let J (j : Fin 3) : Ideal (ZMod p)[X] := span {X-C (v j)}
  have cop : Pairwise (fun i j ↦ IsCoprime (J i) (J j)) := by
    intro k j ne; apply (Ideal.isCoprime_span_singleton_iff ..).mpr
    apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot]; simp only [IsRoot,eval_sub,eval_X,eval_C,sub_ne_zero]; exact inj.ne ne
  have eq : span {(poly i).map (red p)}=⨅ j, J j := by
    rw [E,← Ideal.prod_span_singleton]; have W := prod_eq_iInf_of_pairwise_isCoprime
      (s:=univ) (J:=J) (cop.set_pairwise _); simpa using W
  exact ⟨(reduce (poly i) p).trans ((quotEquivOfEq eq).trans
    ((quotientInfRingEquivPiQuotient J cop).trans (RingEquiv.piCongrRight
      fun j ↦ (quotientSpanXSubCAlgEquiv (v j)).toRingEquiv)))⟩
private lemma notField (p : ℕ) [Fact p.Prime] : ¬IsField (Fin 3 → ZMod p) := by
  intro h; let e : Fin 3 → ZMod p := ![1,0,0]
  have ne : e≠0 := by intro H; exact one_ne_zero (congrFun H 0)
  obtain ⟨a,A⟩ := h.mul_inv_cancel ne; have H : (0:ZMod p)*a 1=1 := congrFun A 1
  simp at H
private noncomputable def quotient (i j : Fin 3) (p : ℕ) (E : R i ≃+* R j) : Res i p ≃+* Res j p :=
  Ideal.quotientEquiv _ _ E (by simp [Ideal.map_span])

private lemma casesInert : IsField (Res 0 5) ∧ IsField (Res 1 5) ∧ IsField (Res 1 11) ∧
    IsField (Res 2 11) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨inert _ _ (by decide +kernel),inert _ _ (by decide +kernel),
    inert _ _ (by decide +kernel),inert _ _ (by decide +kernel)⟩
private lemma casesSplit : Nonempty (Res 2 5 ≃+* (Fin 3 → ZMod 5)) ∧
    Nonempty (Res 0 11 ≃+* (Fin 3 → ZMod 11)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  constructor
  · apply split 2 5 ![0,2,3] (by decide +kernel)
    let v : Fin 3 → ℤ := ![0,2,3]
    have E : poly 2=(∏ j, (X-C (v j)))+5*((1)*X^2+(-12)*X+(-30)) := by
      rw [Fin.prod_univ_three]; dsimp [poly,A,B,v]; norm_num; ring
    rw [E,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat]
    have zero : (5 : (ZMod 5)[X])=0 := by
      simpa only [map_ofNat,map_zero] using
        congrArg (C : ZMod 5 →+* _) (show (5:ZMod 5)=0 by decide)
    rw [zero,zero_mul,add_zero,Polynomial.map_prod]; apply Finset.prod_congr rfl
    intro j _; fin_cases j <;> simp [v,red,map_ofNat]
  · apply split 0 11 ![3,9,10] (by decide +kernel)
    let v : Fin 3 → ℤ := ![3,9,10]
    have E : poly 0=(∏ j, (X-C (v j)))+11*((2)*X^2+(-15)*X+(24)) := by
      rw [Fin.prod_univ_three]; dsimp [poly,A,B,v]; norm_num; ring
    rw [E,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat]
    have zero : (11 : (ZMod 11)[X])=0 := by
      simpa only [map_ofNat,map_zero] using
        congrArg (C : ZMod 11 →+* _) (show (11:ZMod 11)=0 by decide)
    rw [zero,zero_mul,add_zero,Polynomial.map_prod]; apply Finset.prod_congr rfl
    intro j _; fin_cases j <;> simp [v,red,map_ofNat]
private lemma separate (i j : Fin 3) (ne : i ≠ j) : IsEmpty (R i ≃+* R j) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have bad {i j : Fin 3} (p : ℕ) [Fact p.Prime] (h : IsField (Res i p))
      (s : Nonempty (Res j p ≃+* (Fin 3 → ZMod p))) (e : R i ≃+* R j) : False :=
    notField p (((quotient i j p e).trans s.some).symm.toMulEquiv.isField h)
  obtain ⟨h0,h1,h2,h3⟩ := casesInert; obtain ⟨s,t⟩ := casesSplit
  constructor; intro E; fin_cases i <;> fin_cases j
  · exact ne rfl
  · exact bad 11 h2 t E.symm
  · exact bad 5 h0 s E
  · exact bad 11 h2 t E
  · exact ne rfl
  · exact bad 5 h1 s E
  · exact bad 5 h0 s E.symm
  · exact bad 5 h1 s E.symm
  · exact ne rfl

/-- **Splitting at five and eleven distinguishes three cubic fields of discriminant 22356.**
Let $K_i=\mathbb Q(\alpha_i)$ with $\alpha_i$ a root of $f_1=T^3-18T-6$, $f_2=T^3-36T-78$,
$f_3=T^3-54T-150$, so that $\mathbb Z[\alpha_i]$ is the ring of integers. Exactly the third residue
algebra at five and the first at eleven split completely; the other four are fields.

Source: K. Conrad, [*Totally ramified primes and Eisenstein polynomials*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf),
Example 2.13, (2.4) and table, p. 4. The residue-algebra certificates are derived here. -/
public theorem three_cubic_fields_of_discriminant_22356_separated_at_five_and_eleven
    (K : Fin 3 → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (pres : ∀ i, AdjoinRoot (X ^ 3 - C ((![18, 36, 54] : Fin 3 → ℤ) i) * X -
      C ((![6, 78, 150] : Fin 3 → ℤ) i)) ≃+* NumberField.RingOfIntegers (K i)) :
    let res (i : Fin 3) (p : ℕ) :=
      NumberField.RingOfIntegers (K i) ⧸ span {(p:NumberField.RingOfIntegers (K i))}
    (∀ i, NumberField.discr (K i)=22356) ∧ (∀ i j, i≠j → IsEmpty (K i ≃ₐ[ℚ] K j)) ∧
    IsField (res 0 5) ∧ IsField (res 1 5) ∧ Nonempty (res 2 5 ≃+* (Fin 3 → ZMod 5)) ∧
    Nonempty (res 0 11 ≃+* (Fin 3 → ZMod 11)) ∧ IsField (res 1 11) ∧ IsField (res 2 11) := by
  let e (i) : R i ≃+* NumberField.RingOfIntegers (K i) := pres i
  let q (i) (p : ℕ) : Res i p ≃+*
      NumberField.RingOfIntegers (K i) ⧸ span {(p:NumberField.RingOfIntegers (K i))} :=
    Ideal.quotientEquiv _ _ (e i) (by simp [Ideal.map_span])
  obtain ⟨h0,h1,h2,h3⟩ := casesInert; obtain ⟨s,t⟩ := casesSplit
  refine ⟨?_,?_,(q 0 5).symm.toMulEquiv.isField h0,(q 1 5).symm.toMulEquiv.isField h1,
    ⟨(q 2 5).symm.trans s.some⟩,⟨(q 0 11).symm.trans t.some⟩,
    (q 1 11).symm.toMulEquiv.isField h2,(q 2 11).symm.toMulEquiv.isField h3⟩
  · intro i; let B := (basis i).map (e i).toIntAlgEquiv.toLinearEquiv
    rw [← NumberField.discr_eq_discr _ B]; exact (Algebra.discr_eq_discr_of_algEquiv (A:=ℤ)
      (basis i) (e i).toIntAlgEquiv).symm.trans (discr i)
  · intro i j ne; constructor; intro E; exact (separate i j ne).false
      ((e i).trans ((NumberField.RingOfIntegers.mapRingEquiv E.toRingEquiv).trans (e j).symm))

end MetaMathlibExt
