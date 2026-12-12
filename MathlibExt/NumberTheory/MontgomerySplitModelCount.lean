/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Finset
noncomputable section
variable {K : Type*} [Field K]
private abbrev short (a b : K) : WeierstrassCurve K := ⟨0,0,0,a,b⟩
private abbrev poly (a b r : K) := r^3+a*r+b
private abbrev deriv (a r : K) := 3*r^2+a
/-- Existence of a Montgomery model of a short cubic over the ground field. -/
public def hasMarkedMontgomeryPresentation {K : Type*} [Field K] (a b r : K) : Prop :=
  ∃ (A B : K) (C : VariableChange K), C.r=r ∧ B≠0 ∧ A^2≠4 ∧
    C • (⟨0,0,0,a,b⟩ : WeierstrassCurve K)=⟨0,A*B,0,B^2,0⟩
private lemma criterion (a b r : K) (two : (2 : K) ≠ 0) (disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    hasMarkedMontgomeryPresentation a b r ↔ poly a b r=0 ∧ IsSquare (deriv a r) := by
  constructor
  · rintro ⟨A,B,C,cr,_,_,h⟩
    have h1 := congrArg WeierstrassCurve.a₁ h; have h3 := congrArg WeierstrassCurve.a₃ h
    have h4 := congrArg WeierstrassCurve.a₄ h; have h6 := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_def, mul_zero, zero_add, add_zero, sub_zero, cr] at h1 h3 h4 h6
    have ss : C.s=0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left C.u⁻¹.ne_zero)).resolve_left two
    have tt : C.t=0 :=
      (mul_eq_zero.mp
        ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 C.u⁻¹.ne_zero))).resolve_left two
    rw [ss,tt] at h4; rw [tt] at h6; constructor
    · have w := (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 6 C.u⁻¹.ne_zero)
      unfold poly; linear_combination w
    · refine ⟨B*(C.u:K)^2,?_⟩; unfold deriv
      linear_combination (C.u:K)^4*h4 - (3*r^2+a)*pow_mul_pow_eq_one 4 C.u.mul_inv
  · rintro ⟨h,⟨B,d⟩⟩; change 3*r^2+a=B*B at d; change r^3+a*r+b=0 at h
    have identity : 4*a^3+27*b^2 = B^4*(4*B^2-9*r^2) := by
      have A : a=B^2-3*r^2 := by linear_combination d
      have bb : b= -r^3-a*r := by linear_combination h
      rw [bb,A]; ring
    have nz : B≠0 := by rintro rfl; simp [identity] at disc
    refine ⟨3*r/B,B,⟨1,r,0,0⟩,rfl,nz,?_,?_⟩
    · intro e; field_simp at e; apply disc; rw [identity]; linear_combination -(B^4)*e
    · ext <;> simp only [variableChange_def,inv_one,Units.val_one,one_mul,add_zero,zero_add,
        mul_zero,sub_zero,zero_pow (by decide : 2≠0),one_pow,div_mul_cancel₀ _ nz] <;>
        first | linear_combination d | linear_combination h

private lemma jacobi [Fintype K] [DecidableEq K] (ch : ringChar K ≠ 2) :
    (∑ t : K,quadraticChar K t * quadraticChar K (1-t)) = -quadraticChar K (-1) := by
  let f (t : K) := if t=1 then 1 else t/(t-1)
  have inv (t : K) : f (f t)=t := by
    by_cases e : t=1
    · simp [f,e]
    · have n : t-1≠0 := sub_ne_zero.mpr e
      have w : t/(t-1)≠1 := by intro h; field_simp at h; exact one_ne_zero (by linear_combination h)
      simp only [f,ite_eq_right e,ite_eq_right w]; field_simp; ring
  let E : K ≃ K := ⟨f,f,inv,inv⟩
  have H (t : K) : quadraticChar K t * quadraticChar K (1-t)=
      quadraticChar K (-1)*quadraticChar K (E t) - (if t=1 then quadraticChar K (-1) else 0) := by
    by_cases e : t=1
    · subst t; simp [E,f]
    · have n : t-1≠0 := sub_ne_zero.mpr e
      have eq : t*(1-t)=(-1)*(t/(t-1))*(t-1)^2 := by field_simp; ring
      rw [← map_mul,eq,map_mul,map_mul,quadraticChar_sq_one' n,mul_one]; simp [E,f,e]
  simp_rw [H]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,E.sum_comp,quadraticChar_sum_zero ch]; simp
private def complementCount [Fintype K] [DecidableEq K] :=
  (Finset.univ : Finset K).filter (fun t ↦ quadraticChar K t= -1 ∧ quadraticChar K (1-t)= -1)
private lemma shapeCount [Fintype K] [DecidableEq K] (ch : ringChar K ≠ 2) :
    (4:ℤ)*(complementCount (K:=K)).card = Fintype.card K - quadraticChar K (-1) := by
  let c := quadraticChar K
  have value (t : K) : (if c t= -1 ∧ c (1-t)= -1 then (4:ℤ) else 0) = (1-c t)*(1-c (1-t)) := by
    by_cases a : t=0
    · simp [a,c]
    by_cases b : t=1
    · simp [b,c]
    rcases quadraticChar_dichotomy a with u|u <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm b)) with v|v <;>
      norm_num [c,u,v]
  have S := Finset.sum_congr (rfl : (univ : Finset K)=univ) (fun t _ ↦ value t)
  have z : (∑ t : K,c (1-t))=0 :=
    ((Equiv.subLeft (1:K)).sum_comp c).trans (quadraticChar_sum_zero ch)
  simp_rw [show ∀ x y : ℤ,(1-x)*(1-y)=1-x-y+x*y by intros;ring] at S
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.card_univ,mul_one] at S
  dsimp [complementCount]; dsimp [c] at *
  rw [jacobi ch,quadraticChar_sum_zero ch,z] at S; linarith

private def third (p : K × K) := -p.1-p.2
private def coeffs (p : K × K) : K × K :=
  (p.1*p.2 + p.1*third p + p.2*third p,-p.1*p.2*third p)
private def distinct (p : K × K) := p.1≠p.2 ∧ p.1≠third p ∧ p.2≠third p
private lemma factor (p : K × K) (x : K) :
    poly (coeffs p).1 (coeffs p).2 x=(x-p.1)*(x-p.2)*(x-third p) := by
  dsimp [poly,coeffs,third]; ring
private lemma roots (p : K × K) (x : K) : poly (coeffs p).1 (coeffs p).2 x=0 ↔
    x=p.1 ∨ x=p.2 ∨ x=third p := by rw [factor]; simp [or_assoc,sub_eq_zero]
private lemma dfirst (p : K × K) : deriv (coeffs p).1 p.1=(p.1-p.2)*(p.1-third p) := by
  dsimp [coeffs,deriv,third]; ring
private lemma discriminant (p : K × K) (h : distinct p) : 4*(coeffs p).1^3+27*(coeffs p).2^2≠0 := by
  have e : 4*(coeffs p).1^3+27*(coeffs p).2^2= -((p.1-p.2)*(p.1-third p)*(p.2-third p))^2 := by
    dsimp [coeffs,third]; ring
  rw [e]
  exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2.1)) (sub_ne_zero.mpr h.2.2)))
private def good (p : K × K) := distinct p ∧
  ¬IsSquare (deriv (coeffs p).1 p.1) ∧ ¬IsSquare (deriv (coeffs p).1 p.2) ∧
    ¬IsSquare (deriv (coeffs p).1 (third p))
private def exceptional (c : K × K) := (∃ p : K × K, distinct p ∧ coeffs p=c) ∧
  ¬∃ r, hasMarkedMontgomeryPresentation c.1 c.2 r
private lemma good_iff (p : K × K) (two : (2 : K) ≠ 0) :
    good p ↔ distinct p ∧ exceptional (coeffs p) := by
  constructor
  · rintro ⟨d,a,b,c⟩; refine ⟨d,⟨p,d,rfl⟩,?_⟩
    rintro ⟨r,hr⟩; obtain ⟨e,f⟩ := (criterion _ _ _ two (discriminant _ d)).mp hr
    rcases (roots p r).mp e with rfl|rfl|rfl <;> contradiction
  · rintro ⟨d,_,no⟩
    have H (r : K) (h : r=p.1 ∨ r=p.2 ∨ r=third p) : ¬IsSquare (deriv (coeffs p).1 r) :=
      fun s ↦ no ⟨r,(criterion _ _ _ two (discriminant _ d)).mpr ⟨(roots p r).mpr h,s⟩⟩
    exact ⟨d,H _ (Or.inl rfl),H _ (Or.inr (Or.inl rfl)),H _ (Or.inr (Or.inr rfl))⟩
private def six (p : K × K) [DecidableEq K] : Finset (K × K) :=
  {(p.1,p.2),(p.2,p.1),(p.1,third p),(third p,p.1),(p.2,third p),(third p,p.2)}
private lemma sixCard [DecidableEq K] (p : K × K) (d : distinct p) : (six p).card=6 := by
  obtain ⟨x,y⟩ := p; obtain ⟨h,j,k⟩ := d; unfold six;
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; grind)]
  simp
private lemma sixIff [DecidableEq K] (p q : K × K) (h : distinct p) :
    q∈six p ↔ distinct q ∧ coeffs q=coeffs p := by
  obtain ⟨r,s⟩ := p; obtain ⟨x,y⟩ := q
  have d : r≠s ∧ r≠ -r-s ∧ s≠ -r-s := h
  constructor
  · simp only [six,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,third]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      constructor <;> first
        | (dsimp [distinct,third]; grind)
        | (ext <;> dsimp [coeffs,third] <;> ring)
  · rintro ⟨dis,eq⟩
    have R (t : K) (z : t=x ∨ t=y) :=
      (roots (r,s) t).mp (by rw [← eq]; apply (roots (x,y) t).mpr; tauto)
    have a := R x (Or.inl rfl); have b := R y (Or.inr rfl); have ne := dis.1
    simp only [six,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    dsimp only at a b ne; grind
private lemma sixToOne [Finite K] (two : (2 : K) ≠ 0) :
    Nat.card {p : K × K // good p} = 6*Nat.card {c : K × K // exceptional c} := by
  classical
  let montCountFintype := Fintype.ofFinite K
  let f (p : {p : K × K // good p}) : {c : K × K // exceptional c} :=
    ⟨coeffs p.val,((good_iff _ two).mp p.property).2⟩
  have fiber (c : {c : K × K // exceptional c}) : Nat.card {p // f p=c}=6 := by
    obtain ⟨p,hp,H⟩ := c.property.1
    let E : {z // f z=c} ≃ (six p : Type _) :=
      { toFun := fun z ↦
          ⟨z.val.val,(sixIff p _ hp).mpr ⟨z.val.property.1,
            (congrArg Subtype.val z.property).trans H.symm⟩⟩
        invFun := fun z ↦ by
          obtain ⟨dq,g⟩ := (sixIff p z.val hp).mp z.property
          have e := g.trans H
          exact ⟨⟨z.val,(good_iff _ two).mpr ⟨dq,e.symm ▸ c.property⟩⟩,Subtype.ext e⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,sixCard p hp]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp_rw [fiber]; simp [mul_comm]
private def normalized (d t : K) : K × K :=
  let z := -(d+d*t)/3
  (z,z+d)
private lemma nd (d t : K) (h3 : (3 : K) ≠ 0) :
    third (normalized d t)=(normalized d t).1+d*t := by dsimp [third,normalized]; field_simp; ring
private lemma checks [Fintype K] [DecidableEq K] (d t : K) (h3 : (3 : K) ≠ 0) (dd : d ≠ 0) :
    good (normalized d t) ↔ quadraticChar K t= -1 ∧ quadraticChar K (1-t)= -1 ∧
      quadraticChar K (-1)= -1 := by
  let p := normalized d t; let c := quadraticChar K
  have s : p.2=p.1+d := rfl
  have z : third p=p.1+d*t := nd d t h3
  have a : deriv (coeffs p).1 p.1=d^2*t := by rw [dfirst,z,s]; ring
  have zz : 3*p.1= -(d+d*t) := by dsimp [p,normalized]; field_simp
  have b : deriv (coeffs p).1 p.2=d^2*(1-t) := by
    change 3*p.2^2+(p.1*p.2+p.1*third p+p.2*third p)=_
    rw [z,s]; linear_combination (2*p.1+2*d)*zz
  have v : deriv (coeffs p).1 (third p)=d^2*((-1)*t*(1-t)) := by
    change 3*(third p)^2+(p.1*p.2+p.1*third p+p.2*third p)=_
    rw [z,s]; linear_combination (2*p.1+2*d*t)*zz
  have cd := quadraticChar_sq_one' dd
  change good p ↔ _
  simp only [good,a,b,v,← quadraticChar_neg_one_iff_not_isSquare,map_mul,cd,one_mul]
  constructor
  · rintro ⟨_,u,w,q⟩; exact ⟨u,w,by rw [u,w] at q; linarith⟩
  · rintro ⟨u,w,q⟩; refine ⟨?_,u,w,by rw [u,w,q]; decide⟩
    have tq : t≠0 := by rintro rfl; simp at u
    have t1 : 1-t≠0 := by rintro e; rw [e] at w; simp at w
    change p.1≠p.2 ∧ p.1≠third p ∧ p.2≠third p; rw [z,s]
    refine ⟨by simpa using dd,by simpa using (mul_ne_zero dd tq),?_⟩
    intro h; apply mul_ne_zero dd t1; linear_combination h
private lemma normalizedCount [Fintype K] [DecidableEq K] (three : (3 : K) ≠ 0) :
    Nat.card {p : K × K // good p} = if quadraticChar K (-1)= -1 then
      (Fintype.card K-1)*(complementCount (K:=K)).card else 0 := by
  classical
  let d (p : K × K) := p.2-p.1; let t (p : K × K) := (third p-p.1)/d p
  have back (p : K × K) (ne : d p ≠ 0) : normalized (d p) (t p)=p := by
    ext <;> dsimp [normalized,d,t,third] at * <;> field_simp <;> ring
  by_cases minus : quadraticChar K (-1)= -1
  · rw [ite_eq_left minus]; let A := {x : K // x≠0} × (complementCount (K:=K) : Type _)
    let E : A ≃ {p : K × K // good p} :=
      { toFun := fun v ↦
          ⟨normalized v.1.val v.2.val,(checks _ _ three v.1.property).mpr (by
            have h := (Finset.mem_filter.mp v.2.property).2; exact ⟨h.1,h.2,minus⟩)⟩
        invFun := fun v ↦ by
          have dn : d v.val≠0 := sub_ne_zero.mpr v.property.1.1.symm
          have w := (checks _ _ three dn).mp ((back _ dn).symm ▸ v.property)
          exact (⟨d v.val,dn⟩,⟨t v.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.1,w.2.1⟩⟩)
        left_inv := by
          intro v; apply Prod.ext <;> apply Subtype.ext
          · dsimp [d,normalized]; ring
          · change (third (normalized _ _)-_)/(_-_) = _
            rw [nd _ _ three]; dsimp [normalized]; field_simp [v.1.property,three]; ring
        right_inv := fun v ↦ Subtype.ext (back _ (sub_ne_zero.mpr v.property.1.1.symm)) }
    rw [← Nat.card_congr E,Nat.card_prod,← Nat.card_congr (unitsEquivNeZero (G₀:=K)),Nat.card_units,
      Nat.card_eq_fintype_card (α:=K),Nat.card_eq_fintype_card,Fintype.card_coe]
  · rw [ite_eq_right minus]; apply Nat.card_eq_zero.mpr; left; constructor; intro v
    have dn : d v.val≠0 := sub_ne_zero.mpr v.property.1.1.symm
    exact minus ((checks _ _ three dn).mp ((back _ dn).symm ▸ v.property)).2.2
/-- A short cubic splits into three distinct linear factors over the ground field. -/
public def hasThreeDistinctShortRoots {K : Type*} [Field K] (a b : K) : Prop :=
  ∃ r s t : K, r≠s ∧ r≠t ∧ s≠t ∧ r+s+t=0 ∧ a=r*s+r*t+s*t ∧ b= -r*s*t
private lemma splitIff (a b : K) : hasThreeDistinctShortRoots a b ↔
    ∃ p : K × K, distinct p ∧ coeffs p=(a,b) := by
  constructor
  · rintro ⟨r,s,t,h,j,k,e,rfl,rfl⟩
    have z : third (r,s)=t := by dsimp [third]; linear_combination -e
    exact ⟨(r,s),⟨h,z ▸ j,z ▸ k⟩,by simp [coeffs,z]⟩
  · rintro ⟨p,d,e⟩; exact ⟨p.1,p.2,third p,d.1,d.2.1,d.2.2,by dsimp [third];ring,
      (congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
private lemma cycle [Fintype K] [DecidableEq K] (p : K × K) (d : distinct p)
    (minus : quadraticChar K (-1) = -1) (two : (2 : K) ≠ 0) :
    (¬∃ r,hasMarkedMontgomeryPresentation (coeffs p).1 (coeffs p).2 r) ↔
      ((IsSquare (p.2-p.1) ↔ IsSquare (third p-p.2)) ∧
        (IsSquare (third p-p.2) ↔ IsSquare (p.1-third p))) := by
  let c := quadraticChar K
  have N (x y : K) : c (x-y) = -c (y-x) := by
    rw [show x-y=(-1)*(y-x) by ring,map_mul]; dsimp [c]; rw [minus]; ring
  have b : deriv (coeffs p).1 p.2 = (p.2-p.1)*(p.2-third p) := by
    dsimp [deriv,coeffs,third]; ring
  have v : deriv (coeffs p).1 (third p)=(third p-p.2)*(third p-p.1) := by
    dsimp [deriv,coeffs,third]; ring
  have eq : (¬∃ r,hasMarkedMontgomeryPresentation (coeffs p).1 (coeffs p).2 r) ↔ good p := by
    rw [good_iff _ two]; exact ⟨fun no ↦ ⟨d,⟨p,d,rfl⟩,no⟩,fun h ↦ h.2.2⟩
  have h1 := sub_ne_zero.mpr d.1.symm; have h2 := sub_ne_zero.mpr d.2.2.symm
  have h3 := sub_ne_zero.mpr d.2.1
  rw [eq]; simp only [good,d,true_and,dfirst,b,v,← quadraticChar_neg_one_iff_not_isSquare,
    map_mul,← quadraticChar_one_iff_isSquare h1,← quadraticChar_one_iff_isSquare h2,
    ← quadraticChar_one_iff_isSquare h3]
  rw [N p.1 p.2,N p.2 (third p),N (third p) p.1]
  rcases quadraticChar_dichotomy h1 with l|l <;> rcases quadraticChar_dichotomy h2 with m|m <;>
    rcases quadraticChar_dichotomy h3 with n|n <;> norm_num [c,l,m,n]

private lemma finiteCount [Fintype K] (ch : 3 < ringChar K) :
    Nat.card {c : K × K // exceptional c} = if Fintype.card K%4=3 then
      (Fintype.card K^2-1)/24 else 0 := by
  classical
  have h2 : (2 : K) ≠ 0 := by
    exact_mod_cast (CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two (by omega : ringChar K ≠ 2))
  have h3 : (3 : K) ≠ 0 := by
    exact_mod_cast (CharP.cast_ne_zero_of_ne_of_prime K (by decide : Nat.Prime 3)
      (by omega : ringChar K≠3))
  have prod := (sixToOne (K:=K) h2).symm.trans (normalizedCount h3)
  have sign : quadraticChar K (-1)= -1 ↔ Fintype.card K%4=3 := by
    rw [quadraticChar_neg_one_iff_not_isSquare,FiniteField.isSquare_neg_one_iff,not_not]
  by_cases m : Fintype.card K%4=3
  · rw [ite_eq_left m]; rw [ite_eq_left (sign.mpr m)] at prod
    have z := shapeCount (K:=K) (by omega : ringChar K ≠ 2); rw [sign.mpr m] at z
    have q : 0<Fintype.card K := Fintype.card_pos
    have zz : 4*(complementCount (K:=K)).card=Fintype.card K+1 := by omega
    have L : 24*Nat.card {c : K × K // exceptional c}= (Fintype.card K-1)*(Fintype.card K+1) := by
      rw [← zz,show 24=4*6 by decide,Nat.mul_assoc,prod];ring
    have r : Fintype.card K-1+1=Fintype.card K := by omega
    have Z : (Fintype.card K-1)*(Fintype.card K+1)+1=Fintype.card K^2 := by
      generalize H : Fintype.card K=n at *; cases n with
      | zero => omega
      | succ n => simp only [Nat.succ_sub_one]; ring
    omega
  · rw [ite_eq_right m]; rw [ite_eq_right (mt sign.mp m)] at prod; omega
/-- Primality for the explicit field of seven elements. -/
public instance montgomerySevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma seven (a b : ZMod 7) : exceptional (a,b) ↔ a=0 ∧ (b=1 ∨ b= -1) := by
  let test (a b : ZMod 7) := (∃ p : ZMod 7 × ZMod 7, (p.1≠p.2 ∧ p.1≠ -p.1-p.2 ∧ p.2≠ -p.1-p.2) ∧
    (p.1*p.2+p.1*(-p.1-p.2)+p.2*(-p.1-p.2),-p.1*p.2*(-p.1-p.2))=(a,b)) ∧
    ∀ r : ZMod 7,r^3+a*r+b=0 → ∀ u : ZMod 7, 3*r^2+a≠u*u
  have eq : exceptional (a,b) ↔ test a b := by
    change (_ ∧ _) ↔ (_ ∧ _); apply and_congr_right; rintro ⟨p,d,h⟩
    have disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by simpa [h] using discriminant p d
    simp only [not_exists,criterion a b _ (by decide) disc,not_and,IsSquare,poly,deriv]
  rw [eq]; exact (by decide +kernel : ∀ a b : ZMod 7,test a b ↔ a=0 ∧ (b=1 ∨ b= -1)) a b

/-- **Count split short cubics with no Montgomery model over a finite field.**
For $y^2=f(x)=x^3+ax+b$, a rational root $r$ of $f$ can be the abscissa of the two-torsion point
$(0,0)$ of a Montgomery model exactly when $f'(r)=3r^2+a$ is a square. Among nonsingular short
equations with three rational roots, none fail this test at every root when the field size is one
modulo four. For field size three modulo four the number of failing coefficient pairs is the square
of the field size minus one, divided by 24. Over seven elements the only failures have linear
coefficient zero and constant term plus or minus one. These are counts of equations, not isomorphism
classes.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 11, §§11.8
and 11.10, pp. 10, 14, <https://math.mit.edu/classes/18.783/2017/LectureNotes11.pdf#page=14>.
The notes state that the converse fails. The criterion and count are derived. -/
public theorem split_short_cubics_without_montgomery_model_count :
    (∀ (K : Type*) [Field K] (a b r : K), (2 : K) ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (hasMarkedMontgomeryPresentation a b r ↔ r^3+a*r+b=0 ∧ IsSquare (3*r^2+a))) ∧
    (∀ (K : Type*) [Field K] [Fintype K], 3 < ringChar K →
      Nat.card {p : K × K // hasThreeDistinctShortRoots p.1 p.2 ∧
        ¬∃ r,hasMarkedMontgomeryPresentation p.1 p.2 r}=
        if Fintype.card K%4=3 then (Fintype.card K^2-1)/24 else 0) ∧
    (∀ (K : Type*) [Field K] [Fintype K] (r s t : K), (2 : K) ≠ 0 → Fintype.card K % 4 = 3 →
      r + s + t = 0 → r ≠ s → r ≠ t → s ≠ t →
      ((¬∃ x,hasMarkedMontgomeryPresentation (r*s+r*t+s*t) (-r*s*t) x) ↔
        ((IsSquare (s-r) ↔ IsSquare (t-s)) ∧ (IsSquare (t-s) ↔ IsSquare (r-t))))) ∧
    ∀ a b : ZMod 7, (hasThreeDistinctShortRoots a b ∧ ¬∃ r,hasMarkedMontgomeryPresentation a b r) ↔
      a=0 ∧ (b=1 ∨ b= -1) := by
  refine ⟨fun K _ a b r ↦ criterion a b r,?_,?_,?_⟩
  · intro K _ _ h
    classical
    simpa only [splitIff,exceptional] using finiteCount (K:=K) h
  · intro K _ _ r s t two q sum rs rt st
    classical
    have z : third (r,s) = t := by dsimp [third]; linear_combination -sum
    have n : quadraticChar K (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h ↦ FiniteField.isSquare_neg_one_iff.mp h q)
    simpa only [coeffs,z] using cycle (r,s) ⟨rs,z ▸ rt,z ▸ st⟩ n two
  · intro a b; simpa only [splitIff,exceptional] using seven a b

end
end MetaMathlibExt
