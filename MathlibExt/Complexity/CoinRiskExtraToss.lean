/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **When squared-error risk of a coin estimator needs one additional toss.**
Given an arbitrary real estimate $a_k$ after $k$ successes in $n\ge2$ independent
tosses, its mean squared error for the unknown bias is always unbiasedly estimable
from the count in $n+1$ fresh tosses. The original sample size $n$ suffices precisely
when the alternating sum of $\binom nk a_k$ vanishes. Expectations here range over
all strictly interior biases, parameterized by their positive odds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks to compare a product experiment at a
uniformly sampled bias with two other laws. The toss requirement for unbiased risk estimation is
proved here. -/
theorem coin_risk_extra_toss (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℝ) :
    let E := fun m (h : ℕ → ℝ) (t : ℝ) => (∑ k∈range (m+1),(m.choose k:ℝ)*t^k*h k)/(1+t)^m
    let R := fun t : ℝ => E n (fun j => (a j-t/(1+t))^2) t
    let est := fun m => ∃ h : ℕ → ℝ,∀ t>0,E m h t=R t
    est (n+1) ∧ (est n ↔ (∑ j∈range (n+1),(n.choose j:ℝ)*(-1:ℝ)^j*a j)=0) := by
  intro E R est
  let B := fun m (h : ℕ → ℝ) => ∑ k∈range (m+1), C ((m.choose k:ℝ)*h k)*X^k
  have val m h t : (B m h).eval t=∑ k∈range (m+1),(m.choose k:ℝ)*t^k*h k := by
    dsimp only [B]; rw [eval_finsetSum]; apply sum_congr rfl; intro k _; simp; ring
  have deg m h : (B m h).natDegree≤m := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hk))
  let U : ℝ[X] := X+1
  have du : U.natDegree=1 := natDegree_X_add_C (1:ℝ)
  let G := U*B n (fun j => a j^2) - C 2*X*B n a + X^2*U^(n-1)
  have dg : G.natDegree≤n+1 := by
    apply (natDegree_add_le ..).trans; apply max_le
    · apply (natDegree_sub_le ..).trans; apply max_le
      · exact (natDegree_mul_le ..).trans (by rw [du]; linarith only [deg n (fun j => a j^2)])
      · apply (natDegree_mul_le ..).trans; have h := natDegree_C_mul_X_pow_le (2:ℝ) 1
        simp only [pow_one] at h; have z := deg n a; omega
    · apply (natDegree_mul_le ..).trans; rw [natDegree_X_pow,natDegree_pow,du]; omega
  have form t (pt : 0<t) : R t=G.eval t/(1+t)^(n+1) := by
    have nn : 1+t≠0 := by linarith
    have ue : U.eval t=1+t := by simp [U,add_comm]
    have norm : (∑ k∈range (n+1),(n.choose k:ℝ)*t^k)=(1+t)^n := by
      rw [add_comm (1:ℝ) t,add_pow]; apply sum_congr rfl; intro i _; simp [mul_comm]
    have cell k : (n.choose k:ℝ)*t^k*(a k-t/(1+t))^2=
        (n.choose k:ℝ)*t^k*a k^2-(2*t/(1+t))*((n.choose k:ℝ)*t^k*a k)+
          (t/(1+t))^2*((n.choose k:ℝ)*t^k) := by ring
    let Y := (B n a).eval t; let Z := (B n (fun j => a j^2)).eval t
    have expr : R t=(Z-(2*t/(1+t))*Y+(t/(1+t))^2*(1+t)^n)/(1+t)^n := by
      dsimp only [R,E,Y,Z]; rw [val,val,sum_congr rfl (fun k _ => cell k)]
      simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,norm]
    have rhs : G.eval t=(1+t)*Z-2*t*Y+t^2*(1+t)^(n-1) := by
      simp only [G,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,ue,Y,Z]
    have pw : (1+t)^n=(1+t)^(n-1)*(1+t) := by rw [←pow_succ]; congr 1; omega
    have alg (c : ℝ) (hc : c≠0) :
        (Z-2*t/(1+t)*Y+(t/(1+t))^2*(c*(1+t)))/(c*(1+t))=
          ((1+t)*Z-2*t*Y+t^2*c)/(c*(1+t)*(1+t)) := by field_simp [nn,hc]
    rw [expr,rhs,pow_succ (1+t) n]; simp only [pw]; exact alg _ (pow_ne_zero _ nn)
  have repr m (P : ℝ[X]) (d : P.natDegree≤m) : ∃ h : ℕ → ℝ,B m h=P := by
    refine ⟨fun j => P.coeff j/(m.choose j:ℝ),?_⟩
    dsimp only [B]; apply Eq.trans _ (P.as_sum_range_C_mul_X_pow' (n := m+1) (by omega)).symm
    apply sum_congr rfl; intro i hi
    have nz : (m.choose i:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ
      (mem_range.mp hi))).ne'
    congr 2; field_simp
  have uval : U.eval (-1)=0 := by simp [U]
  have minus : G.eval (-1)=2*(∑ k∈range (n+1),(n.choose k:ℝ)*(-1:ℝ)^k*a k) := by
    dsimp only [G]; simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow,uval,
      zero_pow (show n-1≠0 by omega),zero_mul,mul_zero,zero_sub,add_zero,val]; ring
  constructor
  · obtain ⟨h,eq⟩ := repr _ G dg; refine ⟨h,fun t pt => ?_⟩; rw [form t pt,←eq,val]
  · constructor
    · rintro ⟨h,all⟩; have poly : G=U*B n h := by
        apply Polynomial.eq_of_infinite_eval_eq; apply (Set.Ioi_infinite (0:ℝ)).mono
        intro t ht; change 0<t at ht; change G.eval t=(U*B n h).eval t
        have e := all t ht; rw [form t ht] at e
        dsimp only [E] at e; rw [←val] at e; simp only [eval_mul]; have nz : 1+t≠0 := by linarith
        have z := (div_eq_div_iff (pow_ne_zero _ nz) (pow_ne_zero _ nz)).mp e
        rw [pow_succ] at z; rw [show U.eval t=1+t by simp [U,add_comm]]
        apply mul_right_cancel₀ (pow_ne_zero n nz); linarith only [z]
      rw [poly,eval_mul,uval,zero_mul] at minus; linarith only [minus]
    · intro zero; have root : G.IsRoot (-1) := by rw [IsRoot,minus,zero,mul_zero]
      let P := G /ₘ (X-C (-1:ℝ))
      have factor := mul_divByMonic_eq_iff_isRoot.mpr root
      change (X-C (-1:ℝ))*P=G at factor
      have bound : P.natDegree≤n := by
        dsimp only [P]; rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]; omega
      obtain ⟨h,eq⟩ := repr n P bound; refine ⟨h,fun t pt => ?_⟩; rw [form t pt,←factor]
      simp only [eval_mul,eval_sub,eval_X,eval_C]; rw [←eq,val,pow_succ]; dsimp only [E]
      field_simp; ring

end MathlibExt.Probability
