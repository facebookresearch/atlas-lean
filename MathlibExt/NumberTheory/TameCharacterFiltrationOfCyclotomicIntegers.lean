/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.PowerBasis
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic

/-! # Tame character components of the prime cyclotomic uniformizer filtration -/

namespace MetaMathlibExt
open Polynomial PadicInt Module IntermediateField IsCyclotomicExtension Finset
variable {p : ℕ} [hp : Fact (Nat.Prime p)]
private abbrev Z (p : ℕ) [Fact p.Prime] := ℤ_[p]
private abbrev F (p : ℕ) [Fact p.Prime] := ℚ_[p]
private abbrev d (p : ℕ) := p-1
private lemma pos : 0<d p := Nat.sub_pos_of_lt hp.out.one_lt
private lemma small (x : Z p) : ‖x‖<1 ↔ toZMod x=0 := by
  rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod,
      RingHom.mem_ker]
private lemma teich (a : (ZMod p)ˣ) : ∃! x : Z p, x^d p=1 ∧ toZMod x=a.val := by
  let f : ℤ[X] := X^d p-1; let b : Z p := a.val.val
  have U : toZMod b=a.val := (map_natCast ..).trans (ZMod.natCast_zmod_val _)
  have E (x : Z p) : aeval x f=x^d p-1 := by simp [f]
  have D : aeval b f.derivative=(d p:Z p)*b^(d p-1) := by simp [f,derivative_X_pow,map_natCast]
  have dz : (d p:ZMod p)≠0 := fun h ↦ by
    have := Nat.le_of_dvd (pos (p:=p)) ((ZMod.natCast_eq_zero_iff ..).mp h)
    have := hp.out.pos
    dsimp only [d] at *
    omega
  have N : ‖aeval b f.derivative‖=1 := le_antisymm (norm_le_one _) (le_of_not_gt fun h ↦ by
    rw [small,D,map_mul,map_pow,map_natCast,U] at h
    exact (mul_ne_zero dz (pow_ne_zero _ a.ne_zero)) h)
  obtain ⟨x,X,L,_,uniq⟩ := hensels_lemma (F:=f) (a:=b) (by rw [N,one_pow,E,small,map_sub,map_pow,
      map_one,U,ZMod.pow_card_sub_one_eq_one a.ne_zero,sub_self])
  rw [E,sub_eq_zero] at X; rw [N,small,map_sub,U,sub_eq_zero] at L
  refine ⟨x,⟨X,L⟩,?_⟩
  rintro y ⟨Y,T⟩
  apply uniq y (by rw [E,Y,sub_self])
  rw [N,small,map_sub,T,U,sub_self]
private noncomputable def om : (ZMod p)ˣ →* Z p where
  toFun a := (teich a).exists.choose
  map_one' := (teich (1:(ZMod p)ˣ)).unique (teich _).exists.choose_spec (by simp)
  map_mul' a b := (teich (a*b)).unique (teich _).exists.choose_spec (by
    obtain ⟨A,B⟩ := (teich a).exists.choose_spec; obtain ⟨C,D⟩ := (teich b).exists.choose_spec
    exact ⟨by rw [mul_pow,A,C,one_mul],by rw [map_mul,B,D]; rfl⟩)
private lemma omSpec (a : (ZMod p)ˣ) : (om a)^d p=1 ∧ toZMod (om a)=a.val :=
    (teich a).exists.choose_spec
private noncomputable abbrev bin (p : ℕ) (R : Type*) [CommRing R] : R[X] := X^d p+C (p:R)
private lemma eis : (bin p (Z p)).IsEisensteinAt (IsLocalRing.maximalIdeal (Z p)) := by
  have D := pos (p:=p); have m : (bin p (Z p)).Monic := monic_X_pow_add_C _ D.ne'
  constructor
  · rw [m.leadingCoeff]; exact Ideal.one_notMem _
  · intro i I
    rw [bin,natDegree_X_pow_add_C] at I
    rw [bin,coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add,coeff_C]
    split_ifs <;> first | exact Ideal.zero_mem _ | rw [maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [bin,coeff_add,coeff_X_pow,ite_eq_right (by omega),zero_add,coeff_C_zero,
      maximalIdeal_eq_span_p,Ideal.span_singleton_pow,← ker_toZModPow,RingHom.mem_ker,map_natCast,
      ZMod.natCast_eq_zero_iff]
    intro h
    have le := Nat.le_of_dvd hp.out.pos h
    have := hp.out.one_lt
    nlinarith [Nat.mul_lt_mul_of_pos_left ‹1<p› hp.out.pos]
private lemma irred : Irreducible (bin p (F p)) := by
  have m : (bin p (Z p)).Monic := monic_X_pow_add_C _ (pos (p:=p)).ne'
  have H := m.irreducible_iff_irreducible_map_fraction_map (K:=F p) |>.mp
    (eis.irreducible inferInstance m.isPrimitive (by rw [bin,natDegree_X_pow_add_C]; exact pos))
  simpa only [bin,Polynomial.map_add,Polynomial.map_pow,map_X,map_C,map_natCast,
      Polynomial.map_natCast] using H
private noncomputable abbrev ord {K : Type*} [Field K] [Algebra (Z p) K] (z : K) :=
    Algebra.adjoin (Z p) {z}

private lemma castP {K : Type*} [Field K] [Algebra (Z p) K] {z : K} (π : ord (p := p) z)
    (P : π ^ d p = -(p : ord (p := p) z)) : π.val ^ d p = -(p : K) := by
  have h := congrArg (ord (p:=p) z).val P; rw [map_pow,map_neg,map_natCast] at h; exact h
private lemma genOrder {K : Type*} [Field K] [Algebra (Z p) K] [Algebra (F p) K]
    [IsScalarTower (Z p) (F p) K] [IsTorsionFree (Z p) K]
    (z : K) (Z0 : IsPrimitiveRoot z p) (π : ord (p := p) z)
    (P : π ^ d p = -(p : ord (p := p) z)) (U : ∃ y : ord (p := p) z, z - 1 =
        (π : K) + π.val ^ 2 * y.val) :
    Algebra.adjoin (Z p) {(π:K)}=ord (p:=p) z := by
  let O := ord (p:=p) z; let A := Algebra.adjoin (Z p) {(π:K)}
  have iz : IsIntegral (Z p) z := (Z0.isIntegral hp.out.pos).tower_top
  let _ : Module.Finite (Z p) O := (Algebra.adjoin.powerBasis' iz).finite
  have rem (x : K) (X : x∈O) : ∃ (c : Z p) (y : O), x=algebraMap (Z p) K c+π.val*y.val := by
    obtain ⟨u,U⟩ := U
    induction X using Algebra.adjoin_induction with
    | mem x X =>
      obtain rfl := Set.mem_singleton_iff.mp X
      refine ⟨1,1+π*u,?_⟩
      push_cast
      linear_combination U
    | algebraMap r => exact ⟨r,0,by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨c,y,rfl⟩ := ha
      obtain ⟨e,v,rfl⟩ := hb
      exact ⟨c+e,y+v,by push_cast; ring⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨c,y,rfl⟩ := ha; obtain ⟨e,v,rfl⟩ := hb
      refine ⟨c*e,algebraMap (Z p) O c*v+algebraMap (Z p) O e*y+π*y*v,?_⟩; push_cast; ring
  have Aπ : π.val∈A := Algebra.self_mem_adjoin_singleton (Z p) π.val
  have many (n : ℕ) (x : O) : ∃ a : A, ∃ y : O, x.val=a.val+π.val^n*y.val := by
    induction n generalizing x with
    | zero => exact ⟨0,x,by simp⟩
    | succ n ih =>
      obtain ⟨c,y,Y⟩ := rem x x.prop; obtain ⟨a,b,B⟩ := ih y
      refine ⟨algebraMap (Z p) A c+⟨π.val,Aπ⟩*a,b,?_⟩; push_cast; rw [Y,B,pow_succ]; ring
  have sup : O.toSubmodule≤A.toSubmodule ⊔ IsLocalRing.maximalIdeal (Z p) • O.toSubmodule := by
    intro x X; obtain ⟨a,y,Y⟩ := many (d p) ⟨x,X⟩; change x=_ at Y
    have V : π.val^d p= -(p:K) := castP π P
    rw [V,neg_mul] at Y; apply Submodule.mem_sup.mpr; refine ⟨a.val,a.prop, -(p*y.val),?_,Y.symm⟩
    apply Submodule.neg_mem
    have h : (p:Z p)∈IsLocalRing.maximalIdeal (Z p) := by
      rw [maximalIdeal_eq_span_p]; exact Ideal.subset_span (Set.mem_singleton _)
    convert Submodule.smul_mem_smul h (show y.val∈O.toSubmodule from y.prop) using 1
    rw [Algebra.smul_def,map_natCast]
  apply le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr π.prop))
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=IsLocalRing.maximalIdeal (Z p)) _ _ sup
  · exact Module.Finite.iff_fg.mp inferInstance
  · rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
private lemma bases {K : Type*} [Field K] [Algebra (Z p) K] [Algebra (F p) K]
    [IsScalarTower (Z p) (F p) K] [IsCyclotomicExtension {p} (F p) K]
    (z : K) (Z0 : IsPrimitiveRoot z p) (π : ord (p := p) z) (P : π ^ d p = -(p : ord (p := p) z))
    (U : ∃ y : ord (p := p) z, z - 1 = π.val + π.val ^ 2 * y.val) :
    ∃ (B : PowerBasis (Z p) (ord (p:=p) z)) (Q : PowerBasis (F p) K),
      B.gen=π ∧ Q.gen=π.val ∧ B.dim=d p ∧ minpoly (Z p) B.gen=bin p (Z p) ∧
      minpoly (F p) Q.gen=bin p (F p) := by
  let O := ord (p:=p) z; let x := π.val
  let _ : IsTorsionFree (Z p) K := .trans_faithfulSMul (Z p) (F p) K
  have A := genOrder z Z0 π P U
  have r (R : Type) [CommRing R] [Algebra R K] : aeval x (bin p R)=0 := by
    simp only [bin,map_add,map_pow,aeval_X,map_natCast]
    change π.val^d p+_=0
    rw [castP π P,neg_add_cancel]
  have ix : IsIntegral (Z p) x := ⟨bin p _,monic_X_pow_add_C _ pos.ne',r _⟩
  have Fm := (minpoly.eq_of_irreducible_of_monic irred (r (F p)) (monic_X_pow_add_C _ pos.ne')).symm
  have Zm : minpoly (Z p) x=bin p (Z p) := by
    apply Polynomial.map_injective (algebraMap (Z p) (F p)) (FaithfulSMul.algebraMap_injective ..)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (F p) ix,Fm]; simp [bin]
  have top : Algebra.adjoin (F p) {x}=⊤ := by
    apply top_unique; rw [← adjoin_primitive_root_eq_top (A:=F p) Z0]; apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    have incl : Algebra.adjoin (Z p) {x}≤(Algebra.adjoin (F p) {x}).restrictScalars (Z p) :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton (F p) x))
    exact incl (A ▸ Algebra.self_mem_adjoin_singleton (Z p) z)
  let Q := PowerBasis.ofAdjoinEqTop (ix.tower_top (A:=F p)) top
  let B := (Algebra.adjoin.powerBasis' ix).map (Subalgebra.equivOfEq _ _ A)
  have Bx : B.gen=π := by
    apply Subtype.ext
    rw [PowerBasis.map_gen,Subalgebra.equivOfEq_apply,Algebra.adjoin.powerBasis'_gen]
  have Qx : Q.gen=x := PowerBasis.ofAdjoinEqTop_gen ..
  have BM : minpoly (Z p) B.gen=bin p (Z p) := by
    rw [Bx,← minpoly.algHom_eq O.val Subtype.val_injective π]
    exact Zm
  refine ⟨B,Q,Bx,Qx,?_,BM,Qx ▸ Fm⟩; rw [← B.natDegree_minpoly,BM,bin,natDegree_X_pow_add_C]
private lemma residue {O : Type*} [CommRing O] [Algebra (Z p) O] (B : PowerBasis (Z p) O)
    (M : minpoly (Z p) B.gen = bin p (Z p)) (P : B.gen ^ d p = -(p : O)) :
    ∃ r : O →+* ZMod p, (∀ c : Z p, r (algebraMap (Z p) O c)=toZMod c) ∧ r B.gen=0 ∧
      ∀ x : O, r x=0 ↔ B.gen∣x := by
  let _ : Algebra (Z p) (ZMod p) := (toZMod (p:=p)).toAlgebra
  have root : aeval (0:ZMod p) (minpoly (Z p) B.gen)=0 := by rw [M]; simp [bin,zero_pow pos.ne']
  let f := B.lift (0:ZMod p) root; have gen : f B.gen=0 := B.lift_gen ..
  refine ⟨f.toRingHom,fun c ↦ f.commutes c,gen,?_⟩; intro x; constructor
  · intro H
    have W : x∈Algebra.adjoin (Z p) {B.gen} := B.adjoin_gen_eq_top ▸
        (show x∈(⊤:Subalgebra (Z p) O) by trivial)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at W; obtain ⟨g,G⟩ := W
    have h : aeval B.gen g=algebraMap (Z p) O (g.coeff 0)+B.gen*aeval B.gen (g.divX) := by
      conv_lhs => rw [← g.divX_mul_X_add]
      rw [map_add,map_mul,aeval_C,aeval_X]; ring
    change aeval B.gen g=x at G; rw [← G,h] at H ⊢
    change f _=0 at H; rw [map_add,map_mul,gen,zero_mul,add_zero,f.commutes] at H
    have c : (p:Z p)∣g.coeff 0 := by
      rw [← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod,RingHom.mem_ker]
      exact H
    obtain ⟨v,V⟩ := c
    rw [V,map_mul,map_natCast]
    apply dvd_add _ (dvd_mul_right ..)
    rw [← neg_eq_iff_eq_neg.mpr P,neg_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _)
  · rintro ⟨t,rfl⟩; rw [map_mul]; change f B.gen*_=0; rw [gen,zero_mul]
private lemma data {K : Type*} [Field K] [CharZero K] [Algebra (Z p) K] [Algebra (F p) K]
    [IsScalarTower (Z p) (F p) K] [IsCyclotomicExtension {p} (F p) K]
    (z : K) (Z0 : IsPrimitiveRoot z p) (π : ord (p := p) z) (P : π ^ d p = -(p : ord (p := p) z))
    (U : ∃ y : ord (p := p) z, z - 1 = π.val + π.val ^ 2 * y.val) :
    ∃ (B : PowerBasis (Z p) (ord (p:=p) z)) (r : ord (p:=p) z →+* ZMod p)
       (σ : (ZMod p)ˣ → K ≃ₐ[F p] K) (s : (ZMod p)ˣ → ord (p:=p) z →ₐ[Z p] ord (p:=p) z),
      B.gen=π ∧ B.dim=d p ∧ (∀ c : Z p, r (algebraMap _ _ c)=toZMod c) ∧ r π=0 ∧
      (∀ x, r x=0 ↔ π∣x) ∧ (∀ a x, (s a x:K)=σ a x.val) ∧
      (∀ a, σ a z=z^a.val.val ∧ s a π=algebraMap (Z p) _ (om a)*π) ∧
      (∀ a x, r (s a x)=r x) := by
  let O := ord (p:=p) z; obtain ⟨B,Q,Bπ,Qπ,dim,BM,QM⟩ := bases z Z0 π P U
  obtain ⟨r,cR,rπ,ker⟩ := residue B BM (Bπ ▸ P); rw [Bπ] at rπ ker
  let w (a : (ZMod p)ˣ) := algebraMap (Z p) O (om a)
  have OP (a) : aeval (w a*π) (minpoly (Z p) B.gen)=0 := by
    rw [BM]
    simp only [bin,map_add,map_pow,aeval_X,map_natCast,mul_pow,P]
    dsimp only [w]
    rw [← map_pow,(omSpec _).1,map_one,one_mul,neg_add_cancel]
  let s a := B.lift (w a*π) (OP a)
  have sg (a) : s a π=w a*π := (congrArg (s a) Bπ.symm).trans (B.lift_gen _ _)
  have KP (a) : aeval ((w a:K)*π.val) (minpoly (F p) Q.gen)=0 := by
    rw [QM]; simp only [bin,map_add,map_pow,aeval_X,map_natCast,mul_pow,castP π P]
    have h : (w a)^d p=1 := by dsimp [w]; rw [← map_pow,(omSpec _).1,map_one]
    rw [← Subalgebra.coe_pow,h,Subalgebra.coe_one,one_mul,neg_add_cancel]
  let l a := Q.lift ((w a:K)*π.val) (KP a); let _ : FiniteDimensional (F p) K := Q.finite
  let σ a := AlgEquiv.ofBijective (l a) (l a).bijective
  have co (a x) : (s a x:K)=σ a x.val := by
    let l' : O →ₐ[Z p] K := O.val.comp (s a); let r' := ((l a).restrictScalars (Z p)).comp O.val
    have eq : l'=r' := B.algHom_ext (by
      change ((s a B.gen:O):K)=l a B.gen.val
      rw [Bπ,sg,← Qπ,Q.lift_gen]; rfl)
    exact AlgHom.congr_fun eq x
  have inv (a x) : r (s a x)=r x := by
    let c := (r x).val
    have T : r (x-(c:O))=0 := by
      rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
    obtain ⟨y,Y⟩ := (ker _).mp T; have e : x=c+π*y := by linear_combination Y
    conv_lhs => rw [e]; rw [map_add,map_natCast,map_mul,sg,map_add,map_natCast,map_mul,map_mul,rπ,
        mul_zero,zero_mul,add_zero,ZMod.natCast_zmod_val]
  have nz : π≠0 := fun e ↦ by
    rw [e,zero_pow pos.ne',zero_eq_neg] at P
    have h := congrArg O.val P
    rw [map_natCast,map_zero] at h
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:K)≠0) h
  obtain ⟨y,Y⟩ := U; let ζ : O := ⟨z,Algebra.self_mem_adjoin_singleton _ _⟩
  have eq : ζ=1+π+π^2*y := by
    apply Subtype.ext
    change z=1+π.val+π.val^2*y.val
    linear_combination Y
  have powers (n : ℕ) : ∃ v : O, ζ^n=1+n*π+π^2*v := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨v,V⟩ := ih
      refine ⟨v+y+n+n*π*y+π*v+π^2*v*y,?_⟩
      rw [pow_succ,V,eq,Nat.cast_succ]
      ring
  refine ⟨B,r,σ,s,Bπ,dim,cR,rπ,ker,co,?_,inv⟩; intro a; refine ⟨?_,sg a⟩
  obtain ⟨j,J,L⟩ := Z0.eq_pow_of_pow_eq_one (ξ:=σ a z) (by rw [← map_pow,Z0.pow_eq_one,map_one])
  obtain ⟨v,V⟩ := powers j; have M : s a ζ=ζ^j := Subtype.ext ((co a ζ).trans L.symm)
  have S := congrArg (s a) eq; rw [M,V,map_add,map_add,map_one,sg,map_mul,map_pow,sg] at S
  have cancel : (j:O)-w a=π*((w a)^2*s a y-v) := by apply mul_left_cancel₀ nz; linear_combination S
  have red := congrArg r cancel; rw [map_sub,map_natCast,cR,map_mul,rπ,zero_mul,sub_eq_zero] at red
  rw [(omSpec a).2] at red
  have jj : j=a.val.val := by
    have h := congrArg ZMod.val red
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt J] using h
  rw [← jj]; exact L.symm

private lemma orthog (m : ℕ) : (∑ a : (ZMod p)ˣ, (om a)^m)=(if d p∣m then (d p:Z p) else 0) := by
  classical
  let h : (ZMod p)ˣ →* Z p := om^m
  have every : h=1 ↔ d p∣m := by
    constructor
    · intro H; obtain ⟨g,G⟩ := IsCyclic.exists_generator (α:=(ZMod p)ˣ)
      have E := congrArg (fun f : (ZMod p)ˣ →* Z p ↦ f g) H; change (om g)^m=1 at E
      have U := congrArg toZMod E; rw [map_pow,map_one,(omSpec g).2] at U
      have ordg := orderOf_eq_card_of_forall_mem_zpowers G
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out] at ordg
      change p-1∣m
      rw [← ordg]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      exact Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using U)
    · rintro ⟨t,rfl⟩
      apply MonoidHom.ext
      intro a
      change (om a)^(d p*t)=1
      rw [pow_mul,(omSpec a).1,one_pow]
  change ∑ a,h a=_; rw [sum_hom_units]; by_cases D : d p∣m
  · rw [ite_eq_left D,ite_eq_left (every.mpr D),ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  · rw [ite_eq_right D,ite_eq_right (fun H ↦ D (every.mp H)),Nat.cast_zero]
private def cut (d k j : ℕ) := k/d+if j<k%d then 1 else 0
private lemma ceilFacts {d : ℕ} (D : 0 < d) (k j : ℕ) (J : j < d) :
    k≤d*cut d k j+j ∧ (d*cut d k j+j)%d=j ∧
      ∀ m, k≤m → m%d=j → cut d k j≤m/d := by
  have e := Nat.div_add_mod k d; have t := Nat.mod_lt k D
  refine ⟨?_,by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt J],?_⟩
  · dsimp only [cut]; split_ifs
    · rw [Nat.mul_add,mul_one]; omega
    · rw [add_zero]; omega
  · intro m M W; have l := (Nat.div_le_div_right M : k/d≤m/d); have U := Nat.div_add_mod m d
    dsimp only [cut]; split_ifs with X
    · by_contra! h
      have eq : k/d=m/d := by omega
      rw [← eq,W] at U; omega
    · omega
private noncomputable abbrev avg {K : Type*} [Field K] [Algebra (Z p) K] (σ : (ZMod p)ˣ → K → K)
    (j : ℕ) (x : K) : K := (∑ a : (ZMod p)ˣ, algebraMap (Z p) K ((om a)^(d p-j))*σ a x)/(d p:K)
private lemma images {K : Type*} [Field K] [CharZero K] [Algebra (Z p) K] {O : Subalgebra (Z p) K}
    (B : PowerBasis (Z p) O) (π : O) (P : π ^ d p = -(p : O)) (Bg : B.gen = π)
    (s : (ZMod p)ˣ → O →ₐ[Z p] O) (sg : ∀ a, s a π = algebraMap (Z p) O (om a) * π)
    (σ : (ZMod p)ˣ → K → K) (co : ∀ a x, (s a x : K) = σ a x.val) (k j : ℕ) (J : j < d p) :
    {x : K | ∃ y : O, x=avg σ j ((π^k*y:O):K)}=
      {x : K | ∃ c : Z p, x=algebraMap (Z p) K c*(p:K)^cut (d p) k j*π.val^j} := by
  classical
  let L := d p; let I := algebraMap (Z p) K; let C := cut L k j
  have dn : (d p:K)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  have atom (c : Z p) (m : ℕ) : avg σ j ((algebraMap (Z p) O c*π^m:O):K)=
      if m%L=j then I c*π.val^m else 0 := by
    have term (a) : I ((om a)^(d p-j))*σ a (algebraMap (Z p) O c*π^m:O)=
        I ((om a)^(d p-j+m))*(I c*π.val^m) := by
      rw [← co,map_mul,AlgHom.commutes,map_pow (s a),sg,mul_pow,pow_add,map_mul]
      push_cast
      dsimp only [I]
      simp only [map_pow]
      ring
    change (∑ a, I _*σ a _)/(L:K)=_; simp_rw [term]; rw [← sum_mul,← map_sum I,orthog]
    have test : d p∣d p-j+m ↔ m%L=j := by
      have E := Nat.div_add_mod m L; have t := Nat.mod_lt m (pos (p:=p)); dsimp only [L] at *
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      have W : (d p-j)%(d p)=if j=0 then 0 else d p-j := by
        split_ifs with z
        · simp [z]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [W]; by_cases h : j=0
      · simp [h]
      · rw [ite_eq_right h]
        have A := Nat.mod_lt m (pos (p:=p))
        have b : d p-j+m%d p<d p+d p := by omega
        by_cases t : d p-j+m%d p<d p
        · rw [Nat.mod_eq_of_lt t]; omega
        · rw [Nat.mod_eq_sub_mod (by omega : d p≤_),Nat.mod_eq_of_lt (by omega)]; omega
    by_cases T : m%L=j
    · rw [ite_eq_left T,ite_eq_left (test.mpr T),map_natCast]; dsimp only [L]; field_simp
    · rw [ite_eq_right T,ite_eq_right (fun h ↦ T (test.mp h)),map_zero,zero_mul,zero_div]
  have pv : π.val^L= -(p:K) := by
    have h := congrArg O.val P
    rw [map_pow,map_neg,map_natCast] at h
    exact h
  let H : Submodule (Z p) K := Submodule.span (Z p) { (p:K)^C*π.val^j }
  have hmem (x : K) : x∈H ↔ ∃ c : Z p, x=I c*(p:K)^C*π.val^j := by
    rw [Submodule.mem_span_singleton]; constructor <;> rintro ⟨c,e⟩ <;> refine ⟨c,?_⟩
    · rw [← e,Algebra.smul_def]; dsimp only [I]; ring
    · rw [e,Algebra.smul_def]; dsimp only [I]; ring
  have C0 := ceilFacts (d:=L) pos k j J
  ext x; constructor
  · rintro ⟨y,rfl⟩; change ∃ c : Z p, _=I c*(p:K)^C*π.val^j; apply (hmem _).mp
    let c (i : Fin B.dim) := B.basis.repr y i
    have Y : π^k*y=∑ i,algebraMap (Z p) O (c i)*π^(k+i.val) := by
      conv_lhs => rw [← B.basis.sum_repr y]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [B.basis_eq_pow,Bg,Algebra.smul_def,pow_add]
      ring
    have lin (u : Fin B.dim → O) : avg σ j ((∑ i,u i:O):K)=∑ i,avg σ j (u i:K) := by
      dsimp only [avg]; rw [← sum_div]; congr 1; simp_rw [← co,map_sum]
      push_cast; simp_rw [mul_sum]; rw [sum_comm]
    rw [Y,lin]; apply H.sum_mem; intro i _; rw [atom]; split_ifs with Q
    · apply (hmem _).mpr; let m := k+i.val; let v := m/L
      have A : C≤v := C0.2.2 m (by dsimp only [m]; omega) Q
      have e : m=L*v+j := by rw [← Q]; exact (Nat.div_add_mod m L).symm
      refine ⟨c i*(-1)^v*(p:Z p)^(v-C),?_⟩
      change I (c i)*π.val^m=_
      rw [e,pow_add,pow_mul,pv,neg_pow]
      simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
      rw [← mul_assoc,show I (c i)*(-1:K)^v*(p:K)^(v-C)*(p:K)^C=
          I (c i)*(-1:K)^v*(p:K)^v by rw [mul_assoc,← pow_add,Nat.sub_add_cancel A]]
      ring
    · exact H.zero_mem
  · rintro ⟨c,rfl⟩; let n := L*C+j; have N : k≤n := C0.1
    let c' : Z p := c*(-1)^C
    refine ⟨algebraMap (Z p) O c'*π^(n-k),?_⟩
    have e : π^k*(algebraMap (Z p) O c'*π^(n-k))=algebraMap (Z p) O c'*π^n := by
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le N]
    rw [e,atom,ite_eq_left C0.2.1]
    dsimp only [n,c']
    rw [pow_add,pow_mul,pv,map_mul,map_pow,map_neg,map_one,neg_pow]
    have S : (-1:K)^C*(-1:K)^C=1 := by rw [← mul_pow]; norm_num
    change I c*(p:K)^C*π.val^j=_; linear_combination -(I c*(p:K)^C*π.val^j)*S

/-- **Tame character projections of every power of the prime cyclotomic uniformizer.**
In $K=\mathbb Q_p(ζ_p)$ take $π^{p-1}=-p$ with $ζ_p-1\equiv π\pmod{π²}$ in
$O=\mathbb Z_p[ζ_p]$. For $0\le j<d=p-1$, the $j$th character projection of $π^kO$
is exactly $p^{\lceil(k-j)/d\rceil}\mathbb Z_pπ^j$. The reduction map identifies the
successive quotients with $\mathbb F_p$, with $\sigma_a:\zeta_p\mapsto\zeta_p^a$ acting by $a^k$ at
depth $k$. At $p=5$, $k=7$, the four projections are $\pi^8\mathbb Z_5$, $\pi^9\mathbb Z_5$,
$\pi^{10}\mathbb Z_5$ and $\pi^7\mathbb Z_5$. The $j$th projection is
$\frac1d\sum_{a}\omega(a)^{-j}\sigma_a$, where $\omega$ is the Teichmüller character.

Source: K. Conrad, [*Kummer's lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/kummer.pdf),
Lemmas 3–4 and the trace computation following Corollary 6, pp. 2–3, supply the normalized
uniformizer and character action; Appendix A, the proof of Theorem 9, display (5) and the
paragraph after Corollary 10, pp. 7–8, supply the successive quotients. The integral projection
formula is derived. -/
public theorem the_tame_character_projections_of_every_uniformizer_power_in_a_prime_cyclotomic_field
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] [Algebra ℤ_[p] K] [Algebra ℚ_[p] K]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    (z : K) (Z0 : IsPrimitiveRoot z p) (π : Algebra.adjoin ℤ_[p] {z})
    (P : π ^ (p - 1) = -(p : Algebra.adjoin ℤ_[p] {z}))
    (U : ∃ y : Algebra.adjoin ℤ_[p] {z}, z - 1 = π.val + π.val ^ 2 * y.val) :
    let O := Algebra.adjoin ℤ_[p] {z}; let d := p-1
    ∃ (ω : (ZMod p)ˣ →* ℤ_[p]) (σ : (ZMod p)ˣ → K ≃ₐ[ℚ_[p]] K) (r : O →+* ZMod p),
      (∀ a, (ω a)^d=1 ∧ toZMod (ω a)=a.val ∧ σ a z=z^a.val.val ∧
        σ a π.val=algebraMap ℤ_[p] K (ω a)*π.val) ∧
      (∀ k j : ℕ, j<d → let c := k/d+if j<k%d then 1 else 0
        {x : K | ∃ y : O, x=(∑ a : (ZMod p)ˣ, algebraMap ℤ_[p] K ((ω a)^(d-j))*
          σ a ((π^k*y:O):K))/(d:K)}={x : K | ∃ v : ℤ_[p], x=algebraMap ℤ_[p] K v*(p:K)^c*π.val^j}) ∧
      Function.Surjective r ∧ (∀ c : ℤ_[p], r (algebraMap ℤ_[p] O c)=toZMod c) ∧
      (∀ (k : ℕ) (x y : O), π^(k+1)∣π^k*x-π^k*y ↔ r x=r y) ∧
      (∀ (k : ℕ) (a : (ZMod p)ˣ) (x : O), ∃ y : O,
        σ a ((π^k*x:O):K)=((π^k*y:O):K) ∧ r y=a.val^k*r x) := by
  obtain ⟨B,r,σ,s,Bg,_,cr,rπ,ker,co,A,inv⟩ := data z Z0 π P U
  have nz : π≠0 := by
    intro e; rw [e,zero_pow (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne',zero_eq_neg] at P
    have M := congrArg (Algebra.adjoin ℤ_[p] {z}).val P; rw [map_natCast,map_zero] at M
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:K)≠0) M
  refine ⟨om,σ,r,?_,?_,fun y ↦ ⟨(y.val:Algebra.adjoin ℤ_[p] {z}),(map_natCast ..).trans
      (ZMod.natCast_zmod_val y)⟩,cr,?_,?_⟩
  · intro a; refine ⟨(omSpec a).1,(omSpec a).2,(A a).1,?_⟩; rw [← co,(A a).2]; rfl
  · intro k j J; exact images B π P Bg s (fun a ↦ (A a).2) (fun a ↦ σ a) co k j J
  · intro k x y
    rw [← mul_sub,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ nz),← ker,map_sub,sub_eq_zero]
  · intro k a x; let w := algebraMap ℤ_[p] (Algebra.adjoin ℤ_[p] {z}) (om a)
    refine ⟨w^k*s a x,?_,?_⟩
    · dsimp only [w]; rw [← co,map_mul,map_pow,(A a).2,mul_pow]; push_cast; ring
    · rw [map_mul,map_pow,cr,(omSpec a).2,inv]

end MetaMathlibExt
