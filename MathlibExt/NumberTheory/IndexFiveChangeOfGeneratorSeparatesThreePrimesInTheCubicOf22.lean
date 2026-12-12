/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Three residue maps above five after changing the cubic generator -/

namespace MetaMathlibExt
open Polynomial Ideal Finset
local instance ifcogstpitco2Inst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable abbrev f : ℤ[X] := X^3+2*X^2+4*X-2
private abbrev R := AdjoinRoot f
private noncomputable abbrev b : R := AdjoinRoot.root f
private noncomputable abbrev a := -b^2-b-2
private noncomputable abbrev S := Algebra.adjoin ℤ {a}
private def v : Fin 3 → ℤ := ![1,3,4]
private lemma rel : b^3+2*b^2+4*b-2=0 := by
  simpa only [f,map_sub,map_add,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] using
    (AdjoinRoot.mk_self (f:=f))
private lemma repr (x : R) : ∃ m n t : ℤ, x=m+n*a+t*b := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  induction g using Polynomial.induction_on with
  | C m => exact ⟨m,0,0,by simp [eq_intCast]⟩
  | add p q A B => obtain ⟨m,n,t,E⟩ := A; obtain ⟨i,j,k,H⟩ := B
                   exact ⟨m+i,n+j,t+k,by rw [map_add,E,H]; push_cast; ring⟩
  | monomial n z H =>
    obtain ⟨m,n,t,E⟩ := H
    refine ⟨-4*n-2*t,-n-t,m+n-t,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,E,AdjoinRoot.mk_X]; dsimp [a]; push_cast
    linear_combination -(n:R)*rel
private noncomputable def ev (i : Fin 3) : R →+* ZMod 5 :=
  AdjoinRoot.lift (Int.castRingHom _) ((v i:ℤ):ZMod 5) (by
    simp only [f,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat]
    exact (show ∀ j : Fin 3, (v j:ZMod 5)^3+2*(v j)^2+4*v j-2=0 by decide +kernel) i)
private lemma bev (i : Fin 3) : ev i b=(v i:ZMod 5) := AdjoinRoot.lift_root ..
private lemma aev (i : Fin 3) : ev i a=(![1,1,3] : Fin 3 → ZMod 5) i := by
  simp only [a,map_sub,map_neg,map_pow,map_ofNat,bev]; fin_cases i <;> decide +kernel
private lemma sur (i : Fin 3) : Function.Surjective (ev i) := by
  intro y; obtain ⟨m,H⟩ := ZMod.intCast_surjective y; exact ⟨m,by rw [map_intCast,H]⟩
private noncomputable def delta : R →+ ZMod 5 := (ev 1).toAddMonoidHom-(ev 0).toAddMonoidHom
private lemma equalizer : S.toSubring.toAddSubgroup=delta.ker := by
  ext x; constructor
  · intro hx; change ev 1 x-ev 0 x=0; apply sub_eq_zero.mpr
    change x∈Algebra.adjoin ℤ {a} at hx; induction hx using Algebra.adjoin_induction with
    | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; rw [aev,aev]; decide
    | algebraMap => simp
    | add _ _ _ _ E H => simp [E,H]
    | mul _ _ _ _ E H => simp [E,H]
  · obtain ⟨m,n,t,rfl⟩ := repr x; intro hx; change ev 1 _-ev 0 _=0 at hx
    simp only [map_add,map_intCast,map_mul,aev,bev] at hx
    change ((m:ZMod 5)+n*1+t*3)-((m:ZMod 5)+n*1+t*1)=0 at hx
    have T : (t:ZMod 5)=0 :=
      (show ∀ m n t : ZMod 5, (m+n*1+t*3)-(m+n*1+t*1)=0 → t=0 by decide) _ _ _ hx
    obtain ⟨j,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp T
    have aa : a∈S := Algebra.subset_adjoin (by simp)
    have bb : (5:R)*b=a^2+a-2 := by dsimp [a]; linear_combination -(b+0)*rel
    change _∈S; push_cast; rw [mul_right_comm (5:R),bb]
    exact S.add_mem (S.add_mem (S.intCast_mem _) (S.mul_mem (S.intCast_mem _) aa))
      (S.mul_mem (S.sub_mem (S.add_mem (S.pow_mem aa 2) aa) (S.intCast_mem 2)) (S.intCast_mem _))
private lemma idx : S.toSubring.toAddSubgroup.index=5 := by
  rw [equalizer,AddSubgroup.index_eq_card]
  have D : Function.Surjective delta := by
    intro x; obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x; refine ⟨(3*m:R)*b,?_⟩
    change ev 1 _-ev 0 _=_; simp only [map_mul,map_intCast,map_ofNat,bev]
    change 3*(m:ZMod 5)*3-3*m*1=m; exact (show ∀ z : ZMod 5, 3*z*3-3*z*1=z by decide) _
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective delta D).toEquiv).trans
    (Nat.card_zmod 5)
private lemma prim (i : Fin 3) : (RingHom.ker (ev i)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (sur i)
private lemma inj : Function.Injective (fun i ↦ RingHom.ker (ev i)) := by
  intro i j H; have V : b-(v i:ℤ)∈RingHom.ker (ev i) := by simp [RingHom.mem_ker,bev]
  rw [show RingHom.ker (ev i)=RingHom.ker (ev j) from H,RingHom.mem_ker,map_sub,map_intCast,bev,
    sub_eq_zero] at V
  exact (show Function.Injective (fun i : Fin 3 ↦ (v i:ZMod 5)) by decide +kernel) V.symm
private lemma product : (∏ i : Fin 3, RingHom.ker (ev i))=span {(5:R)} := by
  classical
  rw [prod_eq_iInf_of_pairwise_isCoprime (by
    intro i _ j _ h
    exact isCoprime_iff_sup_eq.mpr ((prim i).coprime_of_ne (prim j) (inj.ne h)))]
  simp only [mem_univ,ciInf_pos]; apply le_antisymm _ (le_iInf fun i ↦
    (span_singleton_le_iff_mem _).mpr (by change ev i 5=0; rw [map_ofNat]; decide))
  intro x H; obtain ⟨m,n,t,rfl⟩ := repr x
  have E (i : Fin 3) := Ideal.mem_iInf.mp H i
  simp only [RingHom.mem_ker,map_add,map_mul,map_intCast,aev,bev] at E
  have e0 := E 0; have e1 := E 1; have e2 := E 2
  change (m:ZMod 5)+n*1+t*1=0 at e0; change (m:ZMod 5)+n*1+t*3=0 at e1
  change (m:ZMod 5)+n*3+t*4=0 at e2
  have all : (m:ZMod 5)=0 ∧ (n:ZMod 5)=0 ∧ (t:ZMod 5)=0 :=
    (show ∀ m n t : ZMod 5, m+n*1+t*1=0 → m+n*1+t*3=0 → m+n*3+t*4=0 →
      m=0 ∧ n=0 ∧ t=0 by decide +kernel) _ _ _ e0 e1 e2
  obtain ⟨u,A⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mp all.1
  obtain ⟨w,B⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp all.2.1
  obtain ⟨z,C⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp all.2.2
  apply mem_span_singleton.mpr; refine ⟨u+w*a+z*b,?_⟩; rw [A,B,C]; push_cast; ring

/-- **An index-five change of generator separates two residue primes with the same contraction.**
Let $\beta$ be a root of $T^3+2T^2+4T-2$ and $\alpha=-\beta^2-\beta-2$, a root of $T^3+2T+22$; then
$5\beta=\alpha^2+\alpha-2$ and $\mathbb Z[\alpha]$ has index $5$ in $\mathbb Z[\beta]$. The three
primes of $\mathbb Z[\beta]$ above $5$ send $\beta$ to $1,3,4$ and $\alpha$ to $1,1,3$, so two of
them contract to the same prime of $\mathbb Z[\alpha]$, while the third contracts to a different
one.

Source: K. Conrad, [*Factoring after Dedekind*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekindf.pdf),
Example 5 and footnote 2, p. 5; [*Dedekind’s index theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf),
Example 2.7, p. 3. The order index and labeled contraction calculation are derived here. -/
public theorem index_five_change_of_generator_separates_three_primes_in_the_cubic_of_22 :
    let f : ℤ[X] := X^3+2*X^2+4*X-2; let R := AdjoinRoot f; let b := AdjoinRoot.root f
    let a := -b^2-b-2; let S := Algebra.adjoin ℤ {a}
    a^3+2*a+22=0 ∧ b^3+2*b^2+4*b-2=0 ∧ 5*b=a^2+a-2 ∧ S.toSubring.toAddSubgroup.index=5 ∧
    ∃ e : Fin 3 → R →+* ZMod 5, (∀ i, Function.Surjective (e i) ∧ (RingHom.ker (e i)).IsMaximal ∧
      e i b=(![1,3,4] : Fin 3 → ZMod 5) i ∧ e i a=(![1,1,3] : Fin 3 → ZMod 5) i) ∧
      Function.Injective (fun i ↦ RingHom.ker (e i)) ∧ (∏ i, RingHom.ker (e i))=span {(5:R)} ∧
      ((RingHom.ker (e 0)).comap S.val.toRingHom=(RingHom.ker (e 1)).comap S.val.toRingHom) ∧
      (RingHom.ker (e 2)).comap S.val.toRingHom≠(RingHom.ker (e 0)).comap S.val.toRingHom := by
  dsimp only; refine ⟨?_,rel,?_,idx,ev,?_,inj,product,?_,?_⟩
  · change a^3+2*a+22=0; dsimp [a]; linear_combination (-b^3-b^2-3*b-5)*rel
  · change 5*b=a^2+a-2; dsimp [a]; linear_combination -b*rel
  · intro i; exact ⟨sur i,prim i,(bev i).trans ((show ∀ i : Fin 3, (v i:ZMod 5)=
      (![1,3,4] : Fin 3 → ZMod 5) i by decide +kernel) i),aev i⟩
  · ext x; have H := (show x.val∈S.toSubring.toAddSubgroup from x.property)
    rw [equalizer] at H; change ev 1 x.val-ev 0 x.val=0 at H
    change ev 0 x.val=0 ↔ ev 1 x.val=0; rw [sub_eq_zero.mp H]
  · intro E; let z : S := ⟨a-1,S.sub_mem (Algebra.subset_adjoin (by simp)) S.one_mem⟩
    have H : z ∈ (RingHom.ker (ev 0)).comap S.val.toRingHom := by
      change ev 0 (a-1)=0; rw [map_sub,map_one,aev]; decide
    rw [← E] at H; change ev 2 (a-1)=0 at H; rw [map_sub,map_one,aev] at H
    exact (by decide : (3:ZMod 5)-1≠0) H

end MetaMathlibExt
