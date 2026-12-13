/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Two oscillatory modes impose both a lower and an upper price on a five-tick clock.**
A clock randomizes over the ticks zero through five. Its expected reading must vanish for
every initial pair of each recurrence $y_{n+2}=2a y_{n+1}-B y_n$ and
$y_{n+2}=-2a y_{n+1}-D y_n$. Assume $a>0$, $a^2<B<D$, and $L=B+D-4a^2>0$.
Write $J=2a(D-B)$, $H=BD-J+L+1$, and $m_0=(4+2L-J)/H$. A mean delay $m$ can be
realized exactly when $J/(BD+J)\le m-m_0\le L/(L+J)$. If the two endpoints are reversed
there is no such clock at any mean. The probabilities, including those at ticks four and
five, may not be negative.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation in a dynamical model.
Proved here: the feasible mean-delay interval for the two specified oscillatory recurrences.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem counterrotating_mode_clock_cost (a B D m : ℝ) (ap : 0 < a) (osc : a ^ 2 < B)
    (bd : B < D) (lp : 0 < B + D - 4 * a ^ 2) :
    let J := 2*a*(D-B); let L := B+D-4*a^2; let H := B*D-J+L+1; let base := (4+2*L-J)/H
    let Y := fun k d u v : ℝ => let w := k*v-d*u; let x := k*w-d*v; let y := k*x-d*w
      (![u,v,w,x,y,k*y-d*x] : Fin 6 → ℝ)
    let kill := fun (p : Fin 6 → ℝ) k d => ∀ u v : ℝ,(∑ i,p i*Y k d u v i)=0
    (∃ p : Fin 6 → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∑ i,(i.val:ℝ)*p i)=m ∧
        kill p (2*a) B ∧ kill p (-2*a) D) ↔ m-base∈Icc (J/(B*D+J)) (L/(L+J)) := by
  intro J L H base Y kill
  have bp := (sq_nonneg a).trans_lt osc; have dp := bp.trans bd
  have jp : 0<J := mul_pos (by positivity) (sub_pos.mpr bd)
  have hp : 0<H := by
    have eq : H=(1-2*a+B)*(1+2*a+D) := by dsimp only [H,J,L]; ring
    rw [eq]; apply mul_pos (by nlinarith only [sq_nonneg (1-a),osc]) (by positivity)
  let W := fun s t : ℝ => (![s*(B*D),t*(B*D)-s*J,s*L-t*J,t*L,s,t] : Fin 6 → ℝ)
  have elim s t : kill (W s t) (2*a) B ∧ kill (W s t) (-2*a) D := by
    constructor <;> intro u v <;> simp [W,Y,J,L,Fin.sum_univ_succ] <;> ring
  have sums s t : (∑ i,W s t i)=(s+t)*H ∧ (∑ i,(i.val:ℝ)*W s t i)=(s+t)*(4+2*L-J)+t*H := by
    simp [W,H,Fin.sum_univ_succ]; constructor <;> ring
  have pin p (u : kill p (2*a) B) (v : kill p (-2*a) D) : p=W (p 4) (p 5) := by
    let E := fun i => p i-W (p 4) (p 5) i
    have zero k d (x : kill p k d) (y : kill (W (p 4) (p 5)) k d) : kill E k d := by
      intro b c; dsimp only [E]; simp_rw [sub_mul]; rw [sum_sub_distrib,x,y,sub_self]
    have z := zero _ _ u (elim _ _).1; have j := zero _ _ v (elim _ _).2
    have v₀ := z 1 0; have v₁ := z 0 1; have v₂ := j 1 0; have v₃ := j 0 1
    have e₄ : E 4=0 := sub_self _; have e₅ : E 5=0 := sub_self _
    simp only [mul_zero, mul_one, zero_sub, mul_neg, sub_zero, sub_neg_eq_add, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, e₄, zero_mul, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.cons_val_fin_one, sum_singleton, e₅, add_zero, zero_add,
      neg_mul, neg_neg, Y] at v₀ v₁ v₂ v₃
    have nz : 0<(D-B)^2+8*a^2*(B+D) := by have e := sub_pos.mpr bd; positivity
    have e₃ : E 3=0 := by
      apply (mul_left_cancel₀ nz.ne'); rw [mul_zero]; linear_combination 4*a*(v₂-v₀)+(D-B)*(v₁-v₃)
    have e₂ : E 2=0 := by
      rw [e₃] at v₁ v₃; apply (mul_left_cancel₀ (by positivity : 4*a≠0))
      rw [mul_zero]; linear_combination v₁-v₃
    have e₀ : E 0=0 := by rw [e₃,e₂] at v₀; linear_combination v₀
    have e₁ : E 1=0 := by rw [e₃,e₂] at v₁; linear_combination v₁
    funext i; apply sub_eq_zero.mp; change E i=0; fin_cases i <;> assumption
  have eqbase : base*H=4+2*L-J := div_mul_cancel₀ _ hp.ne'
  have d₁ := add_pos (mul_pos bp dp) jp; have d₂ := add_pos lp jp
  constructor
  · rintro ⟨p,pn,sum,mean,q,r⟩; have eq := pin _ q r; let s := p 4; let t := p 5
    change p=W s t at eq; rw [eq,(sums _ _).1] at sum; rw [eq,(sums _ _).2] at mean
    have id : m-base=t*H := by
      nlinarith only [mean,congrArg (fun x : ℝ => (s+t)*x) eqbase,
        congrArg (fun x : ℝ => x*base) sum]
    have n₁ := pn 1; have n₂ := pn 2; rw [eq] at n₁ n₂
    change 0≤t*(B*D)-s*J at n₁; change 0≤s*L-t*J at n₂
    rw [id]; constructor
    · apply (div_le_iff₀ d₁).mpr
      nlinarith only [congrArg (fun x : ℝ => J*x) sum,mul_nonneg hp.le n₁]
    · apply (le_div_iff₀ d₂).mpr
      nlinarith only [congrArg (fun x : ℝ => L*x) sum,mul_nonneg hp.le n₂]
  · rintro ⟨lb,ub⟩; let x := m-base; let s := (1-x)/H; let t := x/H
    have xp : 0<x := (div_pos jp d₁).trans_le lb
    have xu : x<1 := ub.trans_lt ((div_lt_one d₂).mpr (by linarith only [jp]))
    have sP := div_pos (sub_pos.mpr xu) hp; have tP := div_pos xp hp
    have st : (s+t)*H=1 := by dsimp only [s,t]; field_simp; ring
    have sh : s*H=1-x := div_mul_cancel₀ _ hp.ne'; have th : t*H=x := div_mul_cancel₀ _ hp.ne'
    have n₁ : 0≤t*(B*D)-s*J := by
      apply nonneg_of_mul_nonneg_left _ hp; change J/(B*D+J)≤x at lb
      nlinarith only [(div_le_iff₀ d₁).mp lb,congrArg (fun v : ℝ => B*D*v) th,
        congrArg (fun v : ℝ => J*v) sh]
    have n₂ : 0≤s*L-t*J := by
      apply nonneg_of_mul_nonneg_left _ hp; change x≤L/(L+J) at ub
      nlinarith only [(le_div_iff₀ d₂).mp ub,congrArg (fun v : ℝ => J*v) th,
        congrArg (fun v : ℝ => L*v) sh]
    refine ⟨W s t,?_,(sums _ _).1.trans st,?_,(elim _ _).1,(elim _ _).2⟩
    · intro i; fin_cases i <;> dsimp [W] <;> first | assumption | positivity
    · rw [(sums _ _).2,←eqbase,th]; calc _ = base+x := by linear_combination base*st
                                         _ = m := by dsimp only [x]; ring

end InformationTheory
