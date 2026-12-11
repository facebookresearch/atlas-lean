/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Ramified ideals of the complex affine cubic with constant term minus one -/

namespace MetaMathlibExt
open Polynomial Ideal WeierstrassCurve.Affine
open CoordinateRing
private noncomputable abbrev W : WeierstrassCurve.Affine ℂ := ⟨0,0,0,0,-1⟩
private abbrev A := W.CoordinateRing
private abbrev B := ℂ[X]
private noncomputable abbrev d : B := X^3-1
private abbrev K := RatFunc ℂ
private noncomputable abbrev j := algebraMap B K
private abbrev L := QuadraticAlgebra K (j d) 0
private noncomputable abbrev y : A := AdjoinRoot.root W.polynomial
private lemma nsq : ¬IsSquare (j d) := by
  rintro ⟨u,H⟩; have nd : d.natDegree=3 := by dsimp [d]; compute_degree!
  have dn : d≠0 := by intro z; rw [z,natDegree_zero] at nd; contradiction
  have nz : j d≠0 := by simpa only [map_zero] using (IsFractionRing.injective B K).ne dn
  have un : u≠0 := by intro z; rw [z,zero_mul] at H; contradiction
  have g := congrArg RatFunc.intDegree H
  rw [RatFunc.intDegree_polynomial,nd,RatFunc.intDegree_mul un un] at g
  omega
private noncomputable local instance affineMinusOneNonsquare : Fact (¬IsSquare (j d)) := ⟨nsq⟩
private noncomputable abbrev f : A →+* L := AdjoinRoot.lift ((algebraMap K L).comp j)
  QuadraticAlgebra.omega (by
    have P : W.polynomial=X^2-C d := by simp [WeierstrassCurve.Affine.polynomial,d,sub_eq_add_neg]
    rw [P,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply]
    apply sub_eq_zero.mpr; rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl)
private lemma fy : f y=QuadraticAlgebra.omega := AdjoinRoot.lift_root _
private lemma fc (x : B) : f (algebraMap B A x)=QuadraticAlgebra.C (j x) := AdjoinRoot.lift_of ..
private lemma fm (p q : B) : f (p • (1:A)+q • y)=⟨j p,j q⟩ := by
  simp only [Algebra.smul_def,mul_one,map_add,map_mul,fc,fy]; apply QuadraticAlgebra.ext <;> simp
private lemma squareDen (v : K) (c : B) (h : j d * v ^ 2 = j c) : ∃ q : B, j q=v := by
  have nz := v.denom_ne_zero; have J := IsFractionRing.injective B K
  have ne : j v.denom≠0 := by simpa only [map_zero] using J.ne nz
  have e : d*v.num^2=c*v.denom^2 := by
    apply J; rw [← v.num_div_denom] at h; simp only [map_mul,map_pow]
    field_simp at h; linear_combination h
  have sqfree : Squarefree d :=
    (separable_X_pow_sub_C (n:=3) (1:ℂ) (by norm_num) one_ne_zero).squarefree
  have D : v.denom^2 ∣ d := v.isCoprime_num_denom.symm.pow_left.pow_right.dvd_of_dvd_mul_right
    (show v.denom^2∣d*v.num^2 by rw [e]; exact dvd_mul_left ..)
  obtain ⟨u,U⟩ := sqfree v.denom (by simpa [pow_two] using D)
  refine ⟨v.num*↑(u⁻¹),?_⟩; rw [map_mul,map_units_inv,U,← div_eq_mul_inv]; exact v.num_div_denom
private lemma integralCoords (z : L) (H : IsIntegral B z) : ∃ p q : B, f (p • (1:A)+q • y)=z := by
  obtain ⟨t,T⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral H
  obtain ⟨m,M⟩ := QuadraticAlgebra.norm_mem_range_of_isIntegral H
  change j t=QuadraticAlgebra.trace z at T; rw [QuadraticAlgebra.trace_def] at T
  change j m=QuadraticAlgebra.norm z at M; rw [QuadraticAlgebra.norm_def] at M
  let p := Polynomial.C (1/2:ℂ)*t
  have two : (2:K)*j (Polynomial.C (1/2:ℂ))=1 := by
    rw [show (2:K)=j (Polynomial.C (2:ℂ)) by simp [j,map_ofNat],← map_mul,← Polynomial.C_mul]
    norm_num [j]
  have P : j p=z.re := by dsimp only [p]; rw [map_mul,T]; linear_combination z.re*two
  obtain ⟨q,Q⟩ := squareDen z.im (p^2-m) (by simp only [map_sub,map_pow,P,M]; ring)
  exact ⟨p,q,(fm ..).trans (QuadraticAlgebra.ext P Q)⟩
private lemma normal : IsDedekindDomain A := by
  let _ : Algebra A L := f.toAlgebra
  let _ : IsScalarTower B A L := IsScalarTower.of_algebraMap_eq fun r ↦ (fc r).symm
  let _ : Module.Finite B A := Module.Finite.of_basis (CoordinateRing.basis W)
  let _ : IsIntegralClosure A B L := {
    algebraMap_injective := by
      apply (injective_iff_map_eq_zero _).mpr; intro z Z
      obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
      change f (p • (1:A)+q • y)=0 at Z; rw [fm] at Z
      have P := (IsFractionRing.injective B K)
        (show j p=j 0 by simpa using congrArg QuadraticAlgebra.re Z)
      have Q := (IsFractionRing.injective B K)
        (show j q=j 0 by simpa using congrArg QuadraticAlgebra.im Z)
      simp [P,Q]
    isIntegral_iff := fun {z} ↦ ⟨fun H ↦ by obtain ⟨p,q,E⟩ := integralCoords z H; exact ⟨_,E⟩,
      fun ⟨u,H⟩ ↦ H ▸ (IsIntegral.of_finite B u).algebraMap⟩ }
  exact IsIntegralClosure.isDedekindDomain B K L A


open scoped nonZeroDivisors
private abbrev bits := Multiplicative (ZMod 2 × ZMod 2)
private lemma four {G : Type*} [CommGroup G] (a b c : G) (A : a ^ 2 = 1) (B : b ^ 2 = 1)
    (C : c ^ 2 = 1) (P : a * b * c = 1) (N : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1) :
    ∃ t : bits →* G, Function.Injective t ∧ ∀ z, z∈t.range ↔ z=1 ∨ z=a ∨ z=b ∨ z=c := by
  have ab : a*b=c := by calc a*b = a*b*(c*c) := by rw [← sq,C,mul_one]
                             _ = c := by rw [← mul_assoc,P,one_mul]
  let u (x : bits) := a^x.toAdd.1.val*b^x.toAdd.2.val
  have lift (g : G) (H : g ^ 2 = 1) (i j : ZMod 2) : g^(i+j).val=g^i.val*g^j.val := by
    have E : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
    rcases E i with rfl|rfl <;> rcases E j with rfl|rfl
    · change g^0=g^0*g^0; simp
    · change g^1=g^0*g^1; simp
    · change g^1=g^1*g^0; simp
    · change g^0=g^1*g^1; rw [pow_zero,← pow_add]; exact H.symm
  let t : bits →* G := {
    toFun := u
    map_one' := by change a^0*b^0=1; simp
    map_mul' := fun x y ↦ by
      change a^(x.toAdd.1+y.toAdd.1).val*b^(x.toAdd.2+y.toAdd.2).val=_
      rw [lift a A,lift b B]; dsimp [u]; ac_rfl }
  let e (x y : ZMod 2) : bits := Multiplicative.ofAdd (x,y)
  have e00 : t (e 0 0)=1 := by change a^0*b^0=1; simp
  have e10 : t (e 1 0)=a := by change a^1*b^0=a; simp
  have e01 : t (e 0 1)=b := by change a^0*b^1=b; simp
  have e11 : t (e 1 1)=c := by change a^1*b^1=c; simpa using ab
  have cases (x : bits) : x=e 0 0 ∨ x=e 1 0 ∨ x=e 0 1 ∨ x=e 1 1 :=
    (show ∀ x : ZMod 2 × ZMod 2, x=(0,0) ∨ x=(1,0) ∨ x=(0,1) ∨ x=(1,1) by decide) x
  refine ⟨t,?_,?_⟩
  · apply t.ker_eq_bot_iff.mp; apply le_antisymm _ bot_le; intro x h
    change t x=1 at h; change x=1; rcases cases x with rfl|rfl|rfl|rfl
    · rfl
    · exact (N.1 (e10.symm.trans h)).elim
    · exact (N.2.1 (e01.symm.trans h)).elim
    · exact (N.2.2 (e11.symm.trans h)).elim
  · intro z; constructor
    · rintro ⟨x,rfl⟩; rcases cases x with rfl|rfl|rfl|rfl <;> simp [e00,e10,e01,e11]
    · rintro (rfl|rfl|rfl|rfl) <;>
        first | exact ⟨_,e00⟩ | exact ⟨_,e10⟩ | exact ⟨_,e01⟩ | exact ⟨_,e11⟩

private lemma idealSquareCancel {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : Ideal R) (h : J ≠ 0) (sq : I ^ 2 = J ^ 2) : I=J := by
  classical
  have N : I≠0 := fun H ↦
    (pow_ne_zero 2 h) (by simpa only [H,zero_pow (by decide : 2≠0)] using sq.symm)
  have S := congrArg UniqueFactorizationMonoid.normalizedFactors sq
  simp only [UniqueFactorizationMonoid.normalizedFactors_pow] at S
  have F : UniqueFactorizationMonoid.normalizedFactors I=
      UniqueFactorizationMonoid.normalizedFactors J := by
    apply Multiset.ext.mpr; intro a; have c := congrArg (Multiset.count a) S
    simp only [Multiset.count_nsmul] at c; omega
  have X := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors N)
  have Y := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors h)
  exact X.symm.trans ((congrArg Multiset.prod F).trans Y)

set_option maxHeartbeats 800000 in
-- Assemble the three point ideals and their classes in the explicit coordinate ring.
/-- **Three ramified prime ideals on the affine cubic give a Klein four group of ideal classes.**
Let $A=\mathbb C[x,y]$ with $y^2=x^3-1$, the integral closure of $\mathbb C[x]$ in its quadratic
function field. For each cube root of unity $\zeta$, the ideal $\mathfrak p_\zeta=(x-\zeta,y)$ is
maximal and nonprincipal with $\mathfrak p_\zeta^2=(x-\zeta)$, and $\mathfrak p_1\mathfrak
p_\omega\mathfrak p_{\omega^2}=(y)$. Their three classes have order two and, with the trivial class,
form a Klein four subgroup of the class group.

Source: K. Conrad, [*Ideal factorization*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/idealfactor.pdf),
Examples 5.1 and 5.4, pp. 10–11. The labeled prime ideals and class subgroup are derived here. -/
public theorem three_ramified_ideal_classes_on_the_affine_curve_y_squared_equals_x_cubed_minus_one :
    let W : WeierstrassCurve.Affine ℂ := ⟨0,0,0,0,-1⟩; let A := W.CoordinateRing
    let Y := AdjoinRoot.root W.polynomial
    IsDedekindDomain A ∧ IsIntegralClosure A ℂ[X] W.FunctionField ∧
      ∃ s : Fin 3 → ℂ, Function.Injective s ∧ (∀ z, z^3=1 ↔ ∃ i, s i=z) ∧
      let P (i : Fin 3) := span {XClass W (s i),Y};
      (∀ i, (P i).IsMaximal ∧ Nonempty ((A ⧸ P i) ≃ₐ[ℂ] ℂ) ∧ (P i)^2=span {XClass W (s i)} ∧
        ¬(P i).IsPrincipal) ∧ (∏ i, P i)=span {Y} ∧
      ∃ u : Fin 3 → (FractionalIdeal A⁰ W.FunctionField)ˣ, (∀ i, (u i).val=P i) ∧
        let c (i : Fin 3) := ClassGroup.mk W.FunctionField (u i)
        Function.Injective c ∧ (∀ i, orderOf (c i)=2) ∧
        ∃ t : Multiplicative (ZMod 2 × ZMod 2) →* ClassGroup A, Function.Injective t ∧
          ∀ z, z∈t.range ↔ z=1 ∨ z=c 0 ∨ z=c 1 ∨ z=c 2 := by
  classical
  let _ : IsDedekindDomain A := normal
  let _ : Module.Finite B A := Module.Finite.of_basis (CoordinateRing.basis W)
  let w := Complex.exp (2*Real.pi*Complex.I/3)
  have prim : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let s (i : Fin 3) := w^i.val
  have inj : Function.Injective s := fun i j h ↦ Fin.ext (prim.pow_inj i.isLt j.isLt h)
  have root (i : Fin 3) : (s i)^3=1 := by
    change (w^i.val)^3=1; rw [← pow_mul,mul_comm,pow_mul,prim.pow_eq_one,one_pow]
  have ns (i : Fin 3) : W.Nonsingular (s i) 0 := by
    rw [nonsingular_iff,equation_iff]; constructor
    · simp [root]
    · left; have ne : s i≠0 := by intro z; have h := root i; rw [z] at h; norm_num at h
      simp [ne]
  let P (i : Fin 3) := span {XClass W (s i),y}
  have ident (i : Fin 3) : XYIdeal W (s i) (C 0)=P i := by simp [P,XYIdeal,YClass,y]
  have field (i : Fin 3) : Nonempty ((A ⧸ P i) ≃ₐ[ℂ] ℂ) := by
    rw [← ident]; exact ⟨quotientXYIdealEquiv ((ns i).1)⟩
  have square (i : Fin 3) : (P i)^2=span {XClass W (s i)} := by
    have H := XYIdeal_neg_mul (ns i); simpa only [negY,show W.a₁=0 from rfl,show W.a₃=0 from rfl,
      zero_mul,neg_zero,sub_zero,ident,← pow_two,XIdeal] using H
  let u (i : Fin 3) := XYIdeal' (ns i); let c (i : Fin 3) := ClassGroup.mk W.FunctionField (u i)
  have U (i : Fin 3) : (u i).val=P i := (XYIdeal'_eq (ns i)).trans (congrArg _ (ident i))
  let pt (i : Fin 3) := Point.some (s i) 0 (ns i)
  have cl (i : Fin 3) : Point.toClass (pt i)=Additive.ofMul (c i) := Point.toClass_some (ns i)
  have one (i : Fin 3) : c i≠1 := by
    intro h; have H : Point.toClass (pt i)=0 := (cl i).trans (congrArg Additive.ofMul h)
    exact Point.some_ne_zero (ns i) ((Point.toClass_eq_zero _).mp H)
  have ci : Function.Injective c := by
    intro i j h
    have H := Point.toClass_injective ((cl i).trans ((congrArg Additive.ofMul h).trans (cl j).symm))
    exact inj ((Point.some.injEq ..).mp H).1
  have non (i : Fin 3) : ¬(P i).IsPrincipal := by
    rintro ⟨z,Z⟩; apply one i; apply (ClassGroup.mk_eq_one_of_coe_ideal (U i)).mpr
    change P i=span {z} at Z
    refine ⟨z,?_,Z⟩; intro H; rw [H,span_singleton_zero] at Z
    exact XClass_ne_zero (s i) (Z ▸ (show XClass W (s i)∈P i from subset_span (by simp)))
  have sqc (i : Fin 3) : c i^2=1 := by
    rw [show c i^2=ClassGroup.mk W.FunctionField ((u i)^2) from (map_pow ..).symm]
    apply (ClassGroup.mk_eq_one_of_coe_ideal (I:=(u i)^2) (I':=(P i)^2) (by
      rw [Units.val_pow_eq_pow_val,U,FractionalIdeal.coeIdeal_pow])).mpr
    exact ⟨_,XClass_ne_zero _,square i⟩
  have poly : (X-C (s 0))*(X-C (s 1))*(X-C (s 2))=d := by
    have H := prim.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ,Finset.sum_range_succ] at H
    have h : 1+w+w^2=0 := by simpa using H
    have G := congrArg (C : ℂ →+* B) h; have K := congrArg (C : ℂ →+* B) prim.pow_eq_one
    simp only [map_add,map_one,map_pow,map_zero] at G K
    change (X-C (w^0))*(X-C (w^1))*(X-C (w^2))=X^3-1
    simp only [pow_zero,pow_one,map_one,map_pow]
    linear_combination (-X^2+X)*G+(X-1)*K
  have rel : y^2=algebraMap B A d := by
    have H : W.polynomial=X^2-C d := by simp [WeierstrassCurve.Affine.polynomial,d,sub_eq_add_neg]
    have R := congrArg (AdjoinRoot.mk W.polynomial) H
    rw [AdjoinRoot.mk_self,map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at R
    exact sub_eq_zero.mp R.symm
  have prod : (∏ i, P i)=span {y} := by
    have sqeq : (∏ i, P i)^2=span {y}^2 := by
      rw [Fin.prod_univ_three,mul_pow,mul_pow,square,square,square,
        span_singleton_mul_span_singleton,span_singleton_mul_span_singleton,span_singleton_pow,rel]
      change span {algebraMap B A _*algebraMap B A _*algebraMap B A _}=_
      rw [← map_mul,← map_mul,poly]
    have Yn : y≠0 := by simpa [YClass,y] using (YClass_ne_zero (W':=W) 0)
    have Y : span {y}≠0 := mt span_singleton_eq_bot.mp Yn
    exact idealSquareCancel _ _ Y sqeq
  have cprod : c 0*c 1*c 2=1 := by
    change ClassGroup.mk W.FunctionField (u 0)*ClassGroup.mk W.FunctionField (u 1)*
      ClassGroup.mk W.FunctionField (u 2)=1
    rw [← map_mul,← map_mul]
    apply (ClassGroup.mk_eq_one_of_coe_ideal (I:=(u 0*u 1*u 2)) (I':=P 0*P 1*P 2) (by
      rw [Units.val_mul,Units.val_mul,U,U,U,FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_mul])).mpr
    exact ⟨y,by simpa [YClass,y] using (YClass_ne_zero (W':=W) 0),
      by simpa [Fin.prod_univ_three] using prod⟩
  refine ⟨normal,IsIntegralClosure.of_isIntegrallyClosed A B W.FunctionField,s,inj,?_,?_,
    prod,u,U,ci,
    fun i ↦ orderOf_eq_prime (sqc i) (one i),
    four _ _ _ (sqc 0) (sqc 1) (sqc 2) cprod ⟨one 0,one 1,one 2⟩⟩
  · intro z; constructor
    · intro Z; obtain ⟨i,I,H⟩ := prim.eq_pow_of_pow_eq_one Z; exact ⟨⟨i,I⟩,H⟩
    · rintro ⟨i,rfl⟩; exact root i
  · intro i; obtain ⟨q⟩ := field i
    exact ⟨Ideal.Quotient.maximal_of_isField _ (q.toMulEquiv.isField (Field.toIsField ℂ)),
      ⟨q⟩,square i,non i⟩

end MetaMathlibExt
