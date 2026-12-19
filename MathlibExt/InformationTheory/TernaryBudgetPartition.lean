/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace InformationTheory

open Finset Real

/-- **A half-cost ternary alphabet has an optimal finite-word counting tilt.**
For length $n$, count words of digits zero, one or two whose digit sum is at most $n/2$.
For every $0<r\le1$, the count is bounded by $[(1+r+r^2)/\sqrt r]^n$. Over all $r>0$ this
base has a unique minimum, at $u=(\sqrt{13}-1)/6$, which lies in $(0,1]$. The digit
probabilities proportional to $1,u,u^2$ sum to one and have mean exactly one half. Among
probability laws on the digits zero, one and two with mean at most one half, the largest
Shannon entropy in nats equals the natural logarithm of the optimal base.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.11, (II.2), p. 267, imposes the half-length digit-sum
constraint and asks for the limiting compression error. The counting bound is the Chernoff
bound for uniform digits, Section 15.1, Theorem 15.3(g), p. 293 (not read; unverified). The
maximum entropy under the mean bound is the case $f(j)=j$, $a=1/2$ of Example 5.2, p. 100
(not read; unverified), attained by the Gibbs law at the minimizing parameter, Exercise
III.27(a), p. 336 (not read; unverified); no error-limit claim is made.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ternary_budget_partition (n : ℕ) :
    let cost := fun (w : Fin n → Fin 3) => ∑ i,(w i).val
    let C := univ.filter (fun w => 2*cost w ≤ n)
    let B := fun r : ℝ => (1+r+r^2)/√r
    let u := (√13-1)/6
    let p := fun j : Fin 3 => u^j.val/(1+u+u^2)
    (∀ r : ℝ, 0 < r → r ≤ 1 → (C.card:ℝ) ≤ (B r)^n) ∧
      u ∈ Set.Ioc (0:ℝ) 1 ∧ (∀ r : ℝ, 0 < r → B u ≤ B r ∧ (B u=B r ↔ r=u)) ∧
      (∑ j,p j)=1 ∧ (∑ j,(j.val:ℝ)*p j)=1/2 ∧
      IsGreatest {v | ∃ q : Fin 3 → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j,q j)=1 ∧
        (∑ j,(j.val:ℝ)*q j)≤1/2 ∧ (∑ j,negMulLog (q j))=v} (log (B u)) := by
  classical
  intro cost C B u p
  have s := sq_sqrt (by norm_num : (0:ℝ)≤13)
  have sp := sqrt_nonneg (13:ℝ)
  have up : 0<u := by dsimp [u];nlinarith
  have ul : u≤1 := by dsimp [u];nlinarith
  have quad : 3*u^2+u=1 := by dsimp [u];nlinarith
  have gen (r : ℝ) : (∑ w : Fin n → Fin 3,r^(cost w))=(1+r+r^2)^n := by
    dsimp only [cost];simp_rw [← prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin 3) => r^j.val)]
    simp [Fin.sum_univ_succ,add_assoc]
  have pn : (∑ j,p j)=1 := by
    dsimp only [p];rw [← sum_div];simp [Fin.sum_univ_succ];field_simp;ring
  have pm : (∑ j,(j.val:ℝ)*p j)=1/2 := by
    dsimp only [p];simp [Fin.sum_univ_succ];field_simp;nlinarith
  refine ⟨?_,⟨up,ul⟩,?_,pn,pm,?_⟩
  · intro r rp rl
    have t0 := sqrt_pos.mpr rp
    have t1 : √r≤1 := by simpa using sqrt_le_sqrt rl
    have gt (w : Fin n → Fin 3) (hw : w ∈ C) : (√r)^n ≤ r^(cost w) := by
      have h := pow_le_pow_of_le_one t0.le t1 (mem_filter.mp hw).2
      simpa only [pow_mul,sq_sqrt rp.le] using h
    have h : (C.card:ℝ)*(√r)^n ≤ (1+r+r^2)^n := by
      calc _ = ∑ _ ∈ C,(√r)^n := by simp [nsmul_eq_mul]
           _ ≤ ∑ w ∈ C,r^(cost w) := sum_le_sum fun w hw => gt w hw
           _ ≤ ∑ w,r^(cost w) :=
             sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
           _ = _ := gen r
    dsimp only [B];rw [div_pow];exact (le_div_iff₀ (pow_pos t0 _)).mpr h
  · intro r rp
    let x := √r;let y := √u
    have xp : 0<x := sqrt_pos.mpr rp;have yp : 0<y := sqrt_pos.mpr up
    have xs : x^2=r := sq_sqrt rp.le;have ys : y^2=u := sq_sqrt up.le
    have crit : 3*y^4+y^2=1 := by rw [← ys] at quad;nlinarith
    have factor : (1+r+r^2)*y-(1+u+u^2)*x=(x-y)^2*(y*x^2+2*y^2*x+3*y^3+y) := by
      rw [← xs,← ys];linear_combination (x-y)*crit
    have bracket : 0<y*x^2+2*y^2*x+3*y^3+y := by positivity
    have non := mul_nonneg (sq_nonneg (x-y)) bracket.le
    refine ⟨(div_le_div_iff₀ yp xp).mpr (by linarith),?_⟩
    constructor
    · intro e;have h := (div_eq_div_iff yp.ne' xp.ne').mp e
      change (1+u+u^2)*x=(1+r+r^2)*y at h
      have z : (x-y)^2=0 := (mul_eq_zero.mp
        (by linarith : (x-y)^2*(y*x^2+2*y^2*x+3*y^3+y)=0)).resolve_right bracket.ne'
      have : x=y := by nlinarith
      rw [← xs,← ys,this]
    · rintro rfl;rfl
  · let Z := 1+u+u^2
    have zp : 0<Z := by dsimp [Z];positivity
    have pp j : 0<p j := div_pos (pow_pos up _) zp
    have lg j : log (p j)=(j.val:ℝ)*log u-log Z := by
      rw [show p j=u^j.val/Z from rfl,log_div (pow_pos up _).ne' zp.ne',log_pow]
    have cross (q : Fin 3 → ℝ) (qn : ∑ j,q j=1) :
        (∑ j,-q j*log (p j))=log Z-(∑ j,(j.val:ℝ)*q j)*log u := by
      simp_rw [lg,show ∀ j : Fin 3,-q j*((j.val:ℝ)*log u-log Z)=
        q j*log Z-((j.val:ℝ)*q j)*log u from fun j => by ring]
      rw [sum_sub_distrib,← sum_mul,← sum_mul,qn,one_mul]
    have target : log (B u)=log Z-(1/2)*log u := by
      rw [show B u=Z/√u from rfl,log_div zp.ne' (sqrt_pos.mpr up).ne',log_sqrt up.le];ring
    constructor
    · refine ⟨p,fun j => (pp j).le,pn,pm.le,?_⟩
      change (∑ j,-p j*log (p j))=log (B u)
      rw [cross p pn,pm,target]
    · rintro _ ⟨q,qp,qn,qm,rfl⟩
      have atom j : negMulLog (q j)≤ -q j*log (p j)+p j-q j := by
        rcases (qp j).eq_or_lt with e|e
        · simp [← e,(pp j).le]
        have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (pp j) e)) e.le
        rw [log_div (pp j).ne' e.ne',show q j*(p j/q j-1)=p j-q j by field_simp] at h
        dsimp [negMulLog];linarith
      have h := sum_le_sum (s := univ) fun j _ => atom j
      rw [sum_sub_distrib,sum_add_distrib,cross q qn,pn,qn] at h
      rw [target];nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr qm) (log_nonpos up.le ul)]

end InformationTheory
