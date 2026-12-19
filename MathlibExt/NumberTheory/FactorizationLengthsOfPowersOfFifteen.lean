/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Zsqrtd.Basic
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-! # All lengths of irreducible factorizations of powers of fifteen in the minus-fourteen order -/

namespace MetaMathlibExt
open Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors
open Classical in
private noncomputable def cl {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) : ClassGroup R :=
  if h : I≠0 then ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ else 1
open Classical in
private lemma cl_eq {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R) (h : I ≠ 0) :
    cl I=1 ↔ I.IsPrincipal := by simp only [cl,dite_eq_left h]; exact ClassGroup.mk0_eq_one_iff _
open Classical in
private lemma Clmul {R : Type*} [CommRing R] [IsDedekindDomain R] (I J : Ideal R) (h : I ≠ 0)
    (k : J ≠ 0) : cl (I * J) = cl I * cl J := by
  let i : (Ideal R)⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩
  let j : (Ideal R)⁰ := ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr k⟩
  simp only [cl,dite_eq_left h,dite_eq_left k,dite_eq_left (mul_ne_zero h k)]
  exact ClassGroup.mk0.map_mul i j
open Classical in
private lemma clpow {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R) (h : I ≠ 0)
    (n : ℕ) : cl (I ^ n) = cl I ^ n := by
  let i : (Ideal R)⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩
  simp only [cl,dite_eq_left h,dite_eq_left (pow_ne_zero n h)]; exact ClassGroup.mk0.map_pow i n
private lemma Clprod {R : Type*} [CommRing R] [IsDedekindDomain R] (s : Multiset (Ideal R))
    (nz : ∀ I ∈ s, I ≠ 0) : cl s.prod = (s.map cl).prod := by
  induction s using Multiset.induction_on with
  | empty => change cl 1=1; exact (cl_eq 1 one_ne_zero).mpr ⟨1,by simp⟩
  | cons I s ih =>
    simp only [Multiset.prod_cons,Multiset.map_cons]
    rw [Clmul I s.prod (nz _ (by simp)) (Multiset.prod_ne_zero (fun h ↦
        nz 0 (Multiset.mem_cons_of_mem h) rfl)),ih (fun i m ↦ nz i (by simp [m]))]
private lemma takeCard {α : Type*} (s : Multiset α) (n : ℕ) (H : n ≤ s.card) : ∃ t ≤ s,t.card =
    n := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  refine ⟨l.take n,List.Sublist.subperm (List.take_sublist ..),?_⟩
  simpa using Nat.min_eq_left H
private lemma uniform {G : Type*} [CommGroup G] {α : Type*} (f : α → G) (s : Multiset α) (g : G)
    (h : ∀ i ∈ s, f i = g) : (s.map f).prod = g ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,h a (by simp),ih (fun i m ↦ h i (by simp [m])),
        Multiset.card_cons,pow_succ']
open Classical in
private lemma counts {R : Type*} [CommRing R] [IsDedekindDomain R] (g : ClassGroup R)
    (ord : orderOf g = 4)
    (x : R) (atom : Irreducible x) (s : Multiset (Ideal R)) (S : s.prod = span {x})
    (good : ∀ i ∈ s, Prime i ∧ (cl i = g ∨ cl i = g⁻¹)) :
    let a := s.countP (fun i ↦ cl i=g); let b := s.card-a
    (a=1 ∧ b=1) ∨ (a=4 ∧ b=0) ∨ (a=0 ∧ b=4) := by
  classical
  let A := s.filter (fun i ↦ cl i=g); let B := s.filter (fun i ↦ cl i≠g)
  have AB : A+B=s := Multiset.filter_add_not ..
  have allA (i) (h : i∈A) : cl i=g := (Multiset.mem_filter.mp h).2
  have allB (i) (h : i∈B) : cl i=g⁻¹ := ((good i (Multiset.mem_filter.mp
      h).1).2).resolve_left (Multiset.mem_filter.mp h).2
  have nz (t : Multiset (Ideal R)) (T : t≤s) : t.prod≠0 := Multiset.prod_ne_zero (fun h ↦
      (good 0 (Multiset.mem_of_le T h)).1.ne_zero rfl)
  have nonempty (t : Multiset (Ideal R)) (T : t≤s) (N : t.prod=1) : t.card=0 := by
    by_contra! no; obtain ⟨i,I⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0<t.card)
    have dp := Multiset.dvd_prod I
    rw [N] at dp
    exact (good i (Multiset.mem_of_le T I)).1.not_isUnit (isUnit_of_dvd_one dp)
  have sep (a b : Multiset (Ideal R)) (Ha : a≤A) (Hb : b≤B) (bal : g^a.card*(g⁻¹)^b.card=1) :
      a.card+b.card=0 ∨ a.card+b.card=s.card := by
    let t := a+b; have T : t≤s := AB ▸ add_le_add Ha Hb
    obtain ⟨v,V⟩ := Multiset.le_iff_exists_add.mp T
    have W : v≤s := V ▸ Multiset.le_add_left ..
    have cT : cl t.prod=1 := by
      rw [Clprod _ (fun i h ↦ (good i (Multiset.mem_of_le T h)).1.ne_zero)]
      change ((a+b).map cl).prod=_;rw [Multiset.map_add,Multiset.prod_add,uniform _ _ _ (fun i h ↦
          allA i (Multiset.mem_of_le Ha h)),uniform _ _ _ (fun i h ↦
          allB i (Multiset.mem_of_le Hb h)),bal]
    have pr : cl s.prod=1 := (cl_eq _ (nz _ le_rfl)).mpr ⟨x,S⟩
    rw [V,Multiset.prod_add,Clmul _ _ (nz _ T) (nz _ W),cT,one_mul] at pr
    obtain ⟨p,P⟩ := (cl_eq _ (nz _ T)).mp cT; obtain ⟨q,Q⟩ := (cl_eq _ (nz _ W)).mp pr
    change t.prod=span {p} at P; change v.prod=span {q} at Q
    have assoc : Associated x (p*q) := span_singleton_eq_span_singleton.mp (by rw [← S,V,
        Multiset.prod_add,P,Q,span_singleton_mul_span_singleton])
    have irr := assoc.irreducible_iff.mp atom; rcases irr.isUnit_or_isUnit rfl with h|h
    · left
      exact (Multiset.card_add ..).symm.trans (nonempty t T (P.trans ((span_singleton_eq_top.mpr
          h).trans Ideal.one_eq_top.symm)))
    · right
      have z := nonempty v W (Q.trans ((span_singleton_eq_top.mpr h).trans Ideal.one_eq_top.symm))
      rw [V,Multiset.card_add,z,add_zero]
      exact (Multiset.card_add ..).symm
  have bal : g^A.card*(g⁻¹)^B.card=1 := by
    have pr : cl s.prod=1 := (cl_eq _ (nz _ le_rfl)).mpr ⟨x,S⟩
    rw [← AB,Multiset.prod_add,Clmul _ _ (nz _ (AB ▸ Multiset.le_add_right ..))
        (nz _ (AB ▸ Multiset.le_add_left ..)),Clprod,Clprod,uniform _ _ _ allA,
        uniform _ _ _ allB] at pr
    all_goals first | exact pr | exact fun i h ↦ (good i (Multiset.mem_filter.mp h).1).1.ne_zero
  have ca : s.countP (fun i ↦ cl i=g)=A.card := Multiset.countP_eq_card_filter ..
  have cs : s.card=A.card+B.card := AB ▸ Multiset.card_add ..
  have sn : s.card≠0 := by
    intro h
    rw [Multiset.card_eq_zero.mp h,Multiset.prod_zero] at S
    exact atom.not_isUnit (span_singleton_eq_top.mp (S.symm.trans Ideal.one_eq_top))
  change (_=1 ∧ _=1) ∨ (_=4 ∧ _=0) ∨ (_=0 ∧ _=4); rw [ca,cs]; simp only [Nat.add_sub_cancel_left]
  by_cases a0 : A.card=0
  · rw [a0,pow_zero,one_mul,inv_pow,inv_eq_one] at bal
    have div := orderOf_dvd_iff_pow_eq_one.mpr bal; rw [ord] at div
    obtain ⟨b,H,K⟩ := takeCard B 4 (by omega)
    have t := sep 0 b (by simp) H (by simp [K,inv_pow,← ord,pow_orderOf_eq_one])
    simp [K] at t
    omega
  by_cases b0 : B.card=0
  · rw [b0,pow_zero,mul_one] at bal; have div := orderOf_dvd_iff_pow_eq_one.mpr bal; rw [ord] at div
    obtain ⟨a,H,K⟩ := takeCard A 4 (by omega)
    have t := sep a 0 H (by simp) (by simp [K,← ord,pow_orderOf_eq_one])
    simp [K] at t
    omega
  obtain ⟨a,H,K⟩ := takeCard A 1 (by omega); obtain ⟨b,L,J⟩ := takeCard B 1 (by omega)
  have t := sep a b H L (by simp [K,J]); simp [K,J] at t; omega
open NumberField Module
private lemma integralCoords {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    (m : ℤ) (sf : Squarefree m) (h1 : m ≠ 1) (h4 : m % 4 ≠ 1) (ns : ∀ x : ℤ,m ≠ x * x)
    (s : 𝓞 K) (S : s^2=m) : ∃ e : Zsqrtd m ≃+* 𝓞 K, ∀ z, e z=z.re+z.im*s := by
  let r : {x : 𝓞 K // x*x=(m:ℤ)} := ⟨s,by simpa only [← sq] using S⟩
  let f := Zsqrtd.lift r
  have V (z : Zsqrtd m) : f z=z.re+z.im*s := Zsqrtd.lift_apply_apply r z
  have W : (s:K)^2=m := by exact_mod_cast congrArg Subtype.val S
  have sur : Function.Surjective f := by
    intro x; obtain ⟨a,b,B⟩ := (mem_integralClosure_iff_of_sq_eq hk W sf h1 x).mp x.property
    refine ⟨⟨a,b⟩,RingOfIntegers.ext ?_⟩
    rw [V]
    change (a:K)+b*(s:K)=x
    simpa only [ite_eq_right h4] using B.symm
  exact ⟨RingEquiv.ofBijective f ⟨Zsqrtd.lift_injective r ns,sur⟩,V⟩
private noncomputable abbrev fac {R : Type*} [CommRing R] [IsDedekindDomain R] (x : R) :=
    normalizedFactors (span {x})
private lemma ff {R : Type*} [CommRing R] [IsDedekindDomain R] {x y : R} (X : x ≠ 0)
    (Y : y ≠ 0) : fac (x * y) = fac x + fac y := by
  rw [fac,← span_singleton_mul_span_singleton,normalizedFactors_mul
      (by simpa [span_singleton_eq_bot] using X) (by simpa [span_singleton_eq_bot] using Y)]
open Classical in
private lemma total {R : Type*} [CommRing R] [IsDedekindDomain R] (g : ClassGroup R)
    (O : orderOf g = 4)
    (l : List R) (H : ∀ x ∈ l, Irreducible x) (nz : l.prod ≠ 0) (G : ∀ i ∈ fac l.prod, Prime i ∧
        (cl i = g ∨ cl i = g⁻¹)) :
    ∃ a b c : ℕ, l.length=a+b+c ∧ (fac l.prod).countP (fun i ↦ cl i=g)=a+4*b ∧
        (fac l.prod).card=2*a+4*b+4*c := by
  induction l with
  | nil =>
    have e : fac (1:R)=0 := by rw [fac,span_singleton_one,← Ideal.one_eq_top,normalizedFactors_one]
    exact ⟨0,0,0,rfl,by simp [e],by simp [e]⟩
  | cons x l ih =>
    change x*l.prod≠0 at nz; have X := left_ne_zero_of_mul nz; have Y := right_ne_zero_of_mul nz
    have I := H x (by simp); have F : fac (x::l).prod=fac x+fac l.prod := ff X Y
    rw [F] at G ⊢
    have g1 i (h : i∈fac x) := G i (Multiset.mem_add.mpr (Or.inl h))
    have g2 i (h : i∈fac l.prod) := G i (Multiset.mem_add.mpr (Or.inr h))
    obtain ⟨a,b,c,L,U,V⟩ := ih (fun t m ↦ H t (by simp [m])) Y g2
    have A := counts g O x I _ (Ideal.prod_normalizedFactors_eq_self
        (by simpa [span_singleton_eq_bot] using X)) g1
    let u := (fac x).countP (fun i ↦ cl i=g); let v := (fac x).card
    change (u=1 ∧ v-u=1) ∨ (u=4 ∧ v-u=0) ∨ (u=0 ∧ v-u=4) at A
    simp only [Multiset.countP_add,Multiset.card_add,List.length_cons,L,U,V]
    have B := Multiset.countP_le_card (fun i ↦ cl i=g) (fac x)
    change u≤v at B
    change ∃ aa bb cc : ℕ,a+b+c+1=aa+bb+cc ∧ u+(a+4*b)=aa+4*bb ∧ v+(2*a+4*b+4*c)=2*aa+4*bb+4*cc
    rcases A with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · exact ⟨a+1,b,c,by omega,by omega,by omega⟩
    · exact ⟨a,b+1,c,by omega,by omega,by omega⟩
    · exact ⟨a,b,c+1,by omega,by omega,by omega⟩
open Classical in
private lemma upper {R : Type*} [CommRing R] [IsDedekindDomain R] (g : ClassGroup R)
    (O : orderOf g = 4)
    (w : R) (W : w ≠ 0) (F : (fac w).card = 4) (C : (fac w).countP (fun i ↦ cl i = g) = 2)
    (G : ∀ i ∈ fac w, Prime i ∧ (cl i = g ∨ cl i = g⁻¹)) (n : ℕ) (l : List R) (H : ∀ x ∈ l,
        Irreducible x) (L : l.prod = w ^ n) :
    ∃ j≤n/2,l.length=2*n-2*j := by
  have fx : fac l.prod=n • fac w := by rw [L,fac,← span_singleton_pow,normalizedFactors_pow]
  have sub (n : ℕ) (i : Ideal R) (h : i∈n • fac w) : i∈fac w := by
    induction n with
    | zero => simp at h
    | succ n ih => rw [succ_nsmul] at h; exact (Multiset.mem_add.mp h).elim ih id
  have gg i (h : i∈fac l.prod) := G i (sub _ _ (fx ▸ h))
  obtain ⟨a,b,c,V,E,D⟩ := total g O l H (L ▸ pow_ne_zero n W) gg
  have sz : (n • fac w).card=4*n := by rw [Multiset.card_nsmul,F,mul_comm]
  have count (n : ℕ) : (n • fac w).countP (fun i ↦ cl i=g)=2*n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,Multiset.countP_add,C,ih]; omega
  rw [fx,count] at E; rw [fx,sz] at D; exact ⟨b,by omega,by omega⟩
private lemma lower {R : Type*} [CommMonoid R] (p q x y : R) (P : Irreducible p)
    (Q : Irreducible q) (X : Irreducible x) (Y : Irreducible y) (E : x * y = (p * q) ^ 2)
    (n j : ℕ) (J : j ≤ n / 2) :
    ∃ l : List R, (∀ t∈l, Irreducible t) ∧ l.prod=(p*q)^n ∧ l.length=2*n-2*j := by
  let k := n-2*j
  let l := List.replicate k p ++ List.replicate k q ++ List.replicate j x ++ List.replicate j y
  refine ⟨l,?_,?_,?_⟩
  · intro t h; simp only [l,List.mem_append,List.mem_replicate] at h; aesop
  · simp only [l,List.prod_append,List.prod_replicate]
    rw [show p^k*q^k*x^j*y^j=(p*q)^k*(x*y)^j by rw [mul_pow,mul_pow];ac_rfl,E,← pow_mul,← pow_add,
        show k+2*j=n by dsimp [k]; omega]
  · dsimp only [l,k]; simp;omega
private abbrev R := Zsqrtd (-14)
private lemma vals (z : R) : z.norm=z.re^2+14*z.im^2 := by rw [Zsqrtd.norm_def];ring
private lemma posN {z : R} (Z : z ≠ 0) : 0 < z.norm := by
  rw [vals]
  by_contra! h
  apply Z
  apply Zsqrtd.ext <;> change _=0 <;> nlinarith [sq_nonneg z.re,sq_nonneg z.im]
private lemma irreducibles (z : R) (Z : z = 3 ∨ z = 5 ∨ z = ⟨1, 4⟩ ∨ z = ⟨1, -4⟩) :
    Irreducible z := by
  have lo : 1<z.norm := by rcases Z with rfl|rfl|rfl|rfl <;> decide
  have up : z.norm≤225 := by rcases Z with rfl|rfl|rfl|rfl <;> decide
  have nz : z≠0 := by rintro rfl; contradiction
  refine ⟨fun I ↦ (by have h := Zsqrtd.norm_eq_one_iff.mpr I; omega),?_⟩
  rintro a b W; by_contra! h; obtain ⟨aa,bb⟩ := h
  have NN := congrArg Zsqrtd.norm W; rw [Zsqrtd.norm_mul] at NN
  have A : 1<a.norm := by
    have := posN (show a≠0 by rintro rfl; simp_all)
    rw [← Zsqrtd.norm_eq_one_iff] at aa
    omega
  have B : 1<b.norm := by
    have := posN (show b≠0 by rintro rfl; simp_all)
    rw [← Zsqrtd.norm_eq_one_iff] at bb
    omega
  have small : a.norm≤112 := by
    nlinarith [mul_nonneg (show 0≤a.norm by omega) (show 0≤b.norm-2 by omega)]
  have V := vals a
  have lim : -11≤a.re ∧ a.re≤11 ∧ -3≤a.im ∧ a.im≤3 := by
    constructor <;> [skip;constructor <;> [skip;constructor]] <;> nlinarith [sq_nonneg a.re,
        sq_nonneg a.im,sq_nonneg (a.re+12),sq_nonneg (a.re-12),sq_nonneg (a.im+4),
        sq_nonneg (a.im-4)]
  have Rr := congrArg Zsqrtd.re W; have Ii := congrArg Zsqrtd.im W
  simp only [Zsqrtd.re_mul,Zsqrtd.im_mul] at Rr Ii
  have D : a.norm∣z.re*a.re+14*z.im*a.im := ⟨b.re,by rw [V,Rr,Ii];ring⟩
  have F : a.norm∣z.im*a.re-z.re*a.im := ⟨b.im,by rw [V,Rr,Ii];ring⟩
  have less : a.norm<z.norm := by
    nlinarith [mul_pos (show 0<a.norm by omega) (show 0<b.norm-1 by omega)]
  have cert (U V : ℤ) (G : (U,V)∈({(3,0),(5,0),(1,4),(1,-4)}:Finset (ℤ×ℤ))) :
      ∀ i : Fin 23,∀ j : Fin 7,let a : ℤ := i.val-11;let b : ℤ := j.val-3;let N := a^2+14*b^2
        1<N → N<U^2+14*V^2 → N∣U*a+14*V*b → ¬N∣V*a-U*b := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at G
    rcases G with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have ok : (z.re,z.im)∈({(3,0),(5,0),(1,4),(1,-4)}:Finset (ℤ×ℤ)) := by
    rcases Z with rfl|rfl|rfl|rfl <;> decide
  have T := cert _ _ ok ⟨(a.re+11).toNat,by omega⟩ ⟨(a.im+3).toNat,by omega⟩; dsimp only at T
  rw [Int.toNat_of_nonneg (by omega : 0≤a.re+11),Int.toNat_of_nonneg (by omega : 0≤a.im+3),
      add_sub_cancel_right,add_sub_cancel_right,← V,← vals] at T
  exact T A less D F
private abbrev L {A : Type*} [CommRing A] (w : A) (m k : ℤ) := span ({(m:A),w-k}:Set A)
private lemma split {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = -14) (p k c : ℤ) (P : p =
    2 * k + 1) (E : p * c = -15) :
    L w p 1*L w p (-1)=span {(p:S)} := by
  let I := L w p 1; let J := L w p (-1); change I*J=_
  have pI : (p:S)∈I := subset_span (by simp); have pJ : (p:S)∈J := subset_span (by simp)
  have mI : w-1∈I := by
    change w-1∈span ({(p:S),w-((1:ℤ):S)}:Set S)
    norm_num only [Int.cast_one];exact subset_span (by simp)
  have mJ : w+1∈J := by
    change w+1∈span ({(p:S),w-((-1:ℤ):S)}:Set S);norm_num only [Int.cast_neg,Int.cast_one,
        sub_neg_eq_add];exact subset_span (by simp)
  have pc := congrArg (Int.cast : ℤ → S) E; push_cast at pc
  apply le_antisymm
  · dsimp only [I,J,L]
    simp only [Int.cast_neg,Int.cast_one,sub_neg_eq_add]
    rw [span_pair_mul_span_pair]
    apply span_le.mpr
    rintro x (rfl|rfl|rfl|h)
    · exact mem_span_singleton.mpr (dvd_mul_right ..)
    · exact mem_span_singleton.mpr (dvd_mul_right ..)
    · exact mem_span_singleton.mpr (dvd_mul_left ..)
    obtain rfl := Set.mem_singleton_iff.mp h
    exact mem_span_singleton.mpr ⟨c,by linear_combination W-pc⟩
  · apply (span_singleton_le_iff_mem _).mpr
    have H : (p:S)=(p:S)*p-(k:S)*((p:S)*(w+1)-(w-1)*p) := by
      have eq := congrArg (Int.cast : ℤ → S) P;push_cast at eq;linear_combination -(p:S)*eq
    rw [H]
    exact (I*J).sub_mem (mul_mem_mul pI pJ)
        ((I*J).mul_mem_left _ ((I*J).sub_mem (mul_mem_mul pI mJ) (mul_mem_mul mI pJ)))
private lemma shift {S : Type*} [CommRing S] (w : S) (m k j c : ℤ) (h : k - j = c * m) :
    L w m j=L w m k := by
  have T : w-j=(w-k)+(c:S)*m := by
    have E := congrArg (Int.cast : ℤ → S) h; push_cast at E; linear_combination E
  dsimp only [L]; rw [T,Ideal.span_pair_add_mul_left]
private lemma step {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = -14) (k p m t r s : ℤ)
    (N : k ^ 2 + 14 = t * (m * p)) (U : r * (-2 * k) + s * p =
        1) : L w m k*L w p k=L w (m*p) k := by
  let z := w-(k:S); let A := L w m k; let B := L w p k; let J := L w (m*p) k
  have n : (m:S)*p∈J := by exact_mod_cast (show ((m*p:ℤ):S)∈J from subset_span (by simp))
  have im : (m:S)∈A := subset_span (by simp); have ip : (p:S)∈B := subset_span (by simp)
  have az : z∈A := subset_span (by simp [z])
  have bz : z∈B := subset_span (by simp [z])
  have jz : z∈J := subset_span (by simp [z])
  have zz : z*z=(-2*(k:S))*z-(t:S)*((m:S)*p) := by
    have eq := congrArg (Int.cast : ℤ → S) N
    push_cast at eq
    dsimp only [z]
    linear_combination W-eq
  apply le_antisymm
  · rw [L,L,span_pair_mul_span_pair]; apply span_le.mpr; rintro x (rfl|rfl|rfl|x)
    · exact n
    · exact J.mul_mem_left _ jz
    · exact J.mul_mem_right _ jz
    · obtain rfl := Set.mem_singleton_iff.mp x
      exact zz ▸ J.sub_mem (J.mul_mem_left _ jz) (J.mul_mem_left _ n)
  · apply span_le.mpr; rintro x (rfl|x)
    · simpa using mul_mem_mul im ip
    · obtain rfl := Set.mem_singleton_iff.mp x
      have y := (A*B).add_mem (mul_mem_mul az bz) ((A*B).mul_mem_left (t:S) (mul_mem_mul im ip))
      have eq : z*z+(t:S)*(m*p)=(-2*(k:S))*z := by linear_combination zz
      rw [eq] at y; have e := congrArg (Int.cast : ℤ → S) U; push_cast at e
      have f : z=(r:S)*((-2*k)*z)+(s:S)*(z*p) := by linear_combination -z*e
      change z∈A*B
      rw [f]
      exact (A*B).add_mem ((A*B).mul_mem_left _ y) ((A*B).mul_mem_left _ (mul_mem_mul az ip))
private lemma pairI {A : Type*} [CommRing A] (s p q a b : A) (h : a * p + b * q = 1) :
    span ({p,s}:Set A)*span ({q,s}:Set A)=span {p*q,s} := by
  let I := span ({p,s}:Set A); let J := span ({q,s}:Set A); let L := span ({p*q,s}:Set A)
  have S : s∈L := subset_span (by simp)
  apply le_antisymm
  · rw [span_pair_mul_span_pair]; apply span_le.mpr; intro x hx; rcases hx with rfl|rfl|rfl|hx
    · exact subset_span (by simp)
    · exact L.mul_mem_left _ S
    · exact L.mul_mem_right _ S
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact L.mul_mem_left _ S
  · apply span_le.mpr; rintro x (rfl|hx)
    · exact mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    · have xs := Set.mem_singleton_iff.mp hx; subst x
      have X : p*s∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      have Y : s*q∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      change s∈I*J
      have eqn : s=a*(p*s)+b*(s*q) := by linear_combination -s*h
      exact eqn.symm ▸ (I*J).add_mem ((I*J).mul_mem_left a X) ((I*J).mul_mem_left b Y)


private lemma evaluate {K : Type*} [Field K] [NumberField K] (w : 𝓞 K) (e : R ≃+* 𝓞 K)
    (V : ∀ z, e z = z.re + z.im * w) (p : ℕ) (_P : Nat.Prime p) (k : ℤ) (T : (k : ZMod p) * k =
        -14) :
    ∃ f : 𝓞 K →+* ZMod p, RingHom.ker f=L w p k ∧ f w=k := by
  let f := (Zsqrtd.lift (d:= -14) ⟨(k:ZMod p),by simpa using T⟩).comp e.symm.toRingHom
  have val (z : R) : f (e z)=z.re+z.im*(k:ZMod p) := by
    dsimp only [f,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe]
    rw [e.symm_apply_apply,Zsqrtd.lift_apply_apply]
  have sw : e (⟨0,1⟩:R)=w := by rw [V];change (0:ℤ)+((1:ℤ):𝓞 K)*w=w;norm_num
  have W : f w=k := by rw [← sw,val];norm_num
  refine ⟨f,le_antisymm ?_ ?_,W⟩
  · intro x X; obtain ⟨z,rfl⟩ := e.surjective x; rw [RingHom.mem_ker,val] at X
    obtain ⟨j,J⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re+z.im*k) p).mp (by push_cast;exact X)
    have D : e z=(j:𝓞 K)*p+z.im*(w-k) := by
      rw [V];have E := congrArg (Int.cast : ℤ → 𝓞 K) J;push_cast at E
      linear_combination E
    rw [D];apply Ideal.add_mem
    · apply Ideal.mul_mem_left;exact subset_span (by simp)
    · apply Ideal.mul_mem_left;exact subset_span (by simp)
  · apply span_le.mpr; rintro x (rfl|h)
    · change f ((p:ℤ):𝓞 K)=0;rw [map_intCast];simp
    · obtain rfl := Set.mem_singleton_iff.mp h; change f (w-k)=0;rw [map_sub,W,map_intCast,sub_self]
private lemma fourth {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = -14) : L w 3 1 ^ 4 =
    span {5 - 2 * w} := by
  have H := shift w 3 43 1 14 (by decide)
  rw [H,show L w 3 43^4=((L w 3 43*L w 3 43)*L w 3 43)*L w 3 43 by ring]
  rw [step w W 43 3 3 207 1 29 (by decide) (by decide),step w W 43 3 (3*3) 69 1 29 (by decide)
      (by decide),step w W 43 3 (3*3*3) 23 1 29 (by decide) (by decide)]
  norm_num only [L,Int.cast_mul,Int.cast_ofNat,
      show (3:S)*3*3*3=81 by ring];apply le_antisymm (span_le.mpr ?_)
      ((span_singleton_le_iff_mem _).mpr ?_)
  · rintro x (rfl|h)
    · exact mem_span_singleton.mpr ⟨5+2*w,by linear_combination 4*W⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact mem_span_singleton.mpr ⟨-3-w,by linear_combination -2*W⟩
  · let I : Ideal S := span {81,w-43}
    have a : (81:S)∈I := subset_span (by simp)
    have b : w-43∈I := subset_span (by simp)
    have H : 5-2*w=(-2)*(w-43)-81 := by ring
    rw [H]; exact I.sub_mem (I.mul_mem_left _ b) a
open Classical in
private lemma relations {K : Type*} [Field K] [NumberField K] (w : 𝓞 K) (W : w ^ 2 = -14)
    (e : R ≃+* 𝓞 K) (V : ∀ z, e z = z.re + z.im * w) :
    ∃ g : ClassGroup (𝓞 K),orderOf g=4 ∧ (fac (15:𝓞 K)).card=4 ∧ (fac (15:𝓞 K)).countP (fun i ↦
        cl i=g)=2 ∧ ∀ I∈fac (15:𝓞 K),Prime I ∧ (cl I=g ∨ cl I=g⁻¹) := by
  let A := L w 3 1; let B := L w 3 (-1); let C := L w 5 1; let D := L w 5 (-1)
  have ab : A*B=span {3} := by
    simpa only [Int.cast_ofNat] using split w W 3 1 (-5) (by decide) (by decide)
  have cd : C*D=span {5} := by
    simpa only [Int.cast_ofNat] using split w W 5 2 (-3) (by decide) (by decide)
  have ac : A*C=span {w-1} := by
    dsimp only [A,C,L]
    norm_num only [Int.cast_ofNat,Int.cast_one];rw [pairI _ 3 5 2 (-1) (by norm_num)]
    apply le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr (subset_span (by simp)))
    rintro x (rfl|h)
    · exact mem_span_singleton.mpr ⟨-1-w,by linear_combination W⟩
    · obtain rfl := Set.mem_singleton_iff.mp h; exact mem_span_singleton_self _
  obtain ⟨f,F,M⟩ := evaluate w e V 3 (by decide) 1 (by decide)
  have pL (p : ℕ) (k : ℤ) (P : Nat.Prime p) (T : (k:ZMod p)*k= -14) : Prime (L w p k) := by
    let quadraticLengthsPrime : Fact p.Prime := ⟨P⟩;obtain ⟨h,H,_⟩ := evaluate w e V p P k T
    have n : L w p k≠0 := by
      intro Z;have mem : ((p:ℤ):𝓞 K)∈L w p k := subset_span
          (by simp);rw [Z] at mem;exact P.ne_zero (by exact_mod_cast (show ((p:ℤ):𝓞 K)=0 from mem))
    exact (prime_iff_isPrime n).mpr (H ▸ RingHom.ker_isPrime h)
  have pa : Prime A := pL 3 1 (by decide) (by decide)
  have pb : Prime B := pL 3 (-1) (by decide) (by decide)
  have pc : Prime C := pL 5 1 (by decide) (by decide)
  have pd : Prime D := pL 5 (-1) (by decide) (by decide)
  have abn : A≠B := by
    intro eq
    have h : w+1∈B := by
      change _∈span {_,_}
      convert (subset_span (by simp) : w-((-1:ℤ):𝓞 K)∈L w 3 (-1)) using 1
      norm_num
    rw [← eq] at h;change _∈L w 3 1 at h;norm_num only [Nat.cast_ofNat] at F;rw [← F,
        RingHom.mem_ker,map_add,M,map_one] at h;exact (by decide : ((1:ℤ):ZMod 3)+1≠0) h
  have a4 : A^4=span {5-2*w} := fourth w W
  let N := Zsqrtd.normMonoidHom.comp e.symm.toMonoidHom
  have qN : N (5-2*w)=81 := by
    have E : e (⟨5,-2⟩:R)=5-2*w := by rw [V];change ((5:ℤ):𝓞 K)+((-2:ℤ):𝓞 K)*w=_;push_cast;ring
    rw [← E];change (e.symm (e _)).norm=81;rw [e.symm_apply_apply];decide
  have a2 : cl A^2≠1 := by
    intro h
    rw [← clpow _ pa.ne_zero] at h
    obtain ⟨x,X⟩ := (cl_eq _ (pow_ne_zero 2 pa.ne_zero)).mp h;change A^2=span {x} at X
    have eq : span {x^2}=span {5-2*w} := by rw [← span_singleton_pow,← X,← pow_mul];exact a4
    have J := Int.associated_iff_natAbs.mp ((span_singleton_eq_span_singleton.mp eq).map N)
    rw [map_pow,qN,Int.natAbs_pow] at J
    have Z : (N x).natAbs=9 := (Nat.pow_left_inj (by decide : 2≠0)).mp J
    let z := e.symm x; have n : N x=z.re^2+14*z.im^2 := vals z
    have Y : z.im=0 := by
      by_contra h; have L : N x≤9 := by omega
      nlinarith [sq_pos_of_ne_zero h,sq_nonneg z.re]
    have U : z.re=3 ∨ z.re= -3 := by
      rw [Y] at n; have le := sq_nonneg z.re; have T : N x=9 := by simp at n; omega
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith only [n,T] : z.re^2=(3:ℤ)^2)
    have Ux : x=3 ∨ x= -3 := by
      rw [← e.apply_symm_apply x,V];change (z.re:𝓞 K)+z.im*w=3 ∨ _
      rcases U with u|u <;> rw [u,Y] <;> norm_num
    have XX : A*A=A*B := by rw [← sq,X,ab];rcases Ux with rfl|rfl <;> simp
    exact abn (mul_left_cancel₀ pa.ne_zero XX)
  have po : cl A^4=1 := by rw [← clpow _ pa.ne_zero,cl_eq _ (pow_ne_zero _ pa.ne_zero)];exact ⟨_,a4⟩
  have ord : orderOf (cl A)=4 := by
    have h : orderOf (cl A)∈(4:ℕ).divisors := Nat.mem_divisors.mpr ⟨orderOf_dvd_iff_pow_eq_one.mpr
        po,by decide⟩
    rw [show (4:ℕ).divisors={1,2,4} by decide] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have nd := mt orderOf_dvd_iff_pow_eq_one.mp a2; rcases h with h|h|h
    · rw [h] at nd;norm_num at nd
    · rw [h] at nd;norm_num at nd
    · exact h
  have inv (I J : Ideal (𝓞 K)) (a : 𝓞 K) (i : Prime I) (j : Prime J)
      (r : I*J=span {a}) : cl J=(cl I)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right;rw [← Clmul _ _ i.ne_zero j.ne_zero,
        cl_eq _ (mul_ne_zero i.ne_zero j.ne_zero)];exact ⟨a,r⟩
  have Bc := inv A B _ pa pb ab;have Cc := inv A C _ pa pc ac
  have Dc := inv C D _ pc pd cd
  rw [Cc,inv_inv] at Dc
  have NE : (cl A)⁻¹≠cl A := by
    intro E;apply a2;rw [pow_two]; calc
      cl A*cl A=(cl A)⁻¹*cl A := congrArg (·*cl A) E.symm
      _ = 1 := inv_mul_cancel _
  have FF : fac (15:𝓞 K)={A}+{B}+{C}+{D} := by
    have E : span ({15}:Set (𝓞 K))=A*B*(C*D) := by
      rw [ab,cd,span_singleton_mul_span_singleton];norm_num
    rw [fac,E,normalizedFactors_mul (mul_ne_zero pa.ne_zero pb.ne_zero)
        (mul_ne_zero pc.ne_zero pd.ne_zero),normalizedFactors_mul pa.ne_zero pb.ne_zero,
        normalizedFactors_mul pc.ne_zero pd.ne_zero,normalizedFactors_irreducible pa.irreducible,
        normalizedFactors_irreducible pb.irreducible,normalizedFactors_irreducible pc.irreducible,
        normalizedFactors_irreducible pd.irreducible];simp only [normalize_eq,add_assoc]
  refine ⟨cl A,ord,?_,?_,?_⟩
  · rw [FF];simp
  · have single (J : Ideal (𝓞 K)) : ({J}:Multiset _).countP (fun i ↦
      cl i=cl A)=(if cl J=cl A then 1 else 0) := by
      change (J ::ₘ 0).countP _=_; rw [Multiset.countP_cons,Multiset.countP_zero,zero_add]
    rw [FF];simp only [Multiset.countP_add,single,Bc,Cc,Dc,NE,ite_false,ite_true]
  · rw [FF];intro I H
    simp only [Multiset.mem_add,Multiset.mem_singleton] at H
    rcases H with ((rfl|rfl)|rfl)|rfl <;> simp_all

open Polynomial

public section

/-- **All irreducible factorization lengths of powers of fifteen in the minus-fourteen order.**
The lengths of the factorizations of $15^n$ in $ℤ[√{-14}]$ are precisely $2n-2j$ with
$0\le j\le\lfloor n/2\rfloor$. The shortening block at $n=2$ is the product of the
irreducibles $1+4√{-14}$ and $1-4√{-14}$.

Source: K. Conrad, [*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf),
Examples 3.17–3.18, pp. 5–6, and 9.1–9.2, p. 23.

Source: K. Conrad, [*Class group calculations*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf),
Example 2.3, p. 2. The shortening block and the complete length classification are derived here. -/
theorem all_irreducible_factorization_lengths_of_powers_of_fifteen_in_the_minus_fourteen_order
    (n : ℕ) :
    Irreducible (⟨1,4⟩:Zsqrtd (-14)) ∧ Irreducible (⟨1,-4⟩:Zsqrtd (-14)) ∧
      (⟨1,4⟩:Zsqrtd (-14))*⟨1,-4⟩=225 ∧
      ∀ k : ℕ, (∃ l : List (Zsqrtd (-14)), (∀ a∈l,Irreducible a) ∧ l.prod=15^n ∧ l.length=k) ↔
        ∃ j≤n/2, k=2*n-2*j := by
  classical
  let p : ℚ[X] := X^2-C (-14)
  have ir : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun x h ↦
      by nlinarith [sq_nonneg x])
  let minusFourteenPrimePolynomial : Fact (Irreducible p) := ⟨ir⟩
  let K := AdjoinRoot p; let t : K := AdjoinRoot.root p
  have deg : finrank ℚ K=2 := by
    rw [(AdjoinRoot.powerBasis ir.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
    simp [p]
  have S : t^2= -14 := by
    have H := AdjoinRoot.eval₂_root p
    simp [p,eval₂_pow,t] at H ⊢
    linear_combination H
  let w : 𝓞 K := ⟨t,IsIntegral.of_pow (n:=2) (by decide)
      (by rw [S]; exact (isIntegral_natCast (R:=ℤ) (B:=K) 14).neg)⟩
  have W : w^2= -14 := RingOfIntegers.ext S
  have sf : Squarefree (-14:ℤ) := by
    rw [← Int.squarefree_natAbs];change Squarefree (14:ℕ);decide +kernel
  obtain ⟨e,V⟩ := integralCoords deg (-14) sf (by decide) (by decide) (fun x E ↦
      by nlinarith [sq_nonneg x]) w (by norm_num;exact W)
  obtain ⟨g,O,F,C,G⟩ := relations w W e V
  have A := irreducibles (⟨1,4⟩:R) (by tauto);have B := irreducibles (⟨1,-4⟩:R) (by tauto)
  refine ⟨A,B,by decide,?_⟩;intro k;constructor
  · rintro ⟨l,I,P,rfl⟩
    have J : ∀ x∈l.map e,Irreducible x := by
      intro x h
      obtain ⟨z,Z,rfl⟩ := List.mem_map.mp h;exact (MulEquiv.irreducible_iff e).mpr (I z Z)
    have Q : (l.map e).prod=(15:𝓞 K)^n := by rw [← map_list_prod e,P,map_pow,map_ofNat]
    simpa using upper g O (15:𝓞 K) (by norm_num) F C G n _ J Q
  · rintro ⟨j,J,rfl⟩
    convert lower (3:R) (5:R) ⟨1,4⟩ ⟨1,-4⟩ (irreducibles _ (Or.inl rfl))
        (irreducibles _ (Or.inr (Or.inl rfl))) A B (by decide) n j J using 2
    norm_num

end

end MetaMathlibExt
