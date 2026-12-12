/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Matrix Polynomial
open scoped BigOperators

/-- **The category probabilities are determined up to order by the indicator covariance spectrum.**
Let two finite probability vectors have the same label set. Form each matrix with
entries $p_i\mathbf1_{i=j}-p_ip_j$, the covariance of the indicators in one draw.
Its characteristic polynomial determines the unordered multiset of all label masses,
including zeros and repeated values. More precisely, if $P(X)=\prod_i(X-p_i)$ and
there are $n$ labels, the covariance characteristic polynomial is $X^2P'-nXP$.
A positive label mass is itself a root of the covariance polynomial exactly when a
second label has that mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.33(a), p. 240, asks about vector-valued scores on finite
alphabets. Recovery of the label mass multiset from the one-hot covariance characteristic
polynomial is proved here. -/
theorem categorical_covariance_spectrum {I : Type*} [Fintype I] [DecidableEq I] (p q : I → ℝ)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    let K := fun v : I → ℝ => diagonal v-vecMulVec v v
    let P := fun v : I → ℝ => ∏ i,(X-C (v i))
    let n := Fintype.card I
    (K p).charpoly=X^2*(P p).derivative-C (n:ℝ)*X*P p ∧
      ((K p).charpoly=(K q).charpoly ↔ univ.val.map p=univ.val.map q) ∧
      ∀ i,0<p i → ((K p).charpoly.eval (p i)=0 ↔ ∃ j,j≠i ∧ p j=p i) := by
  classical
  intro K P n
  have form (v : I → ℝ) (sum : (∑ i,v i)=1) :
      (K v).charpoly=X^2*(P v).derivative-C (n:ℝ)*X*P v := by
    apply Polynomial.funext; intro t
    let a := fun i => t-v i; let Z := ∏ i,a i
    let D := fun i => ∏ j∈univ.erase i,a j
    have eq : Matrix.scalar I t-K v=diagonal a+vecMulVec v v := by
      ext i j; by_cases h : i=j <;> simp [K,a,scalar_apply,h]; ring
    rw [eval_charpoly,eq,det_add_vecMulVec,det_diagonal,adjugate_diagonal]
    have deriv : (P v).derivative.eval t=∑ i,D i := by
      dsimp only [P,D,a]; rw [derivative_prod_finset]; simp [eval_finsetSum,eval_prod]
    have pol : (P v).eval t=Z := by simp [P,Z,a,eval_prod]
    simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,deriv,pol,dotProduct,mulVec_diagonal]
    have cell i : v i*(D i*v i)=t^2*D i-(t+v i)*Z := by
      have e : (t-v i)*D i=Z := mul_prod_erase univ a (mem_univ i)
      linear_combination -(t+v i)*e
    change Z+(∑ i,v i*(D i*v i))=t^2*(∑ i,D i)-(n:ℝ)*t*Z
    simp_rw [cell,sum_sub_distrib,←mul_sum,←sum_mul,sum_add_distrib,sum_const,
      nsmul_eq_mul,card_univ,sum]
    dsimp only [n]; ring
  have mon v : (P v).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have deg v : (P v).natDegree=n := by
    dsimp only [P]; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp [n]
  have coeff (v : I → ℝ) (i : ℕ) : (X^2*(P v).derivative-C (n:ℝ)*X*P v).coeff (i+1)=
      ((i:ℝ)-n)*(P v).coeff i := by
    rw [coeff_sub, mul_assoc (C _) X _,coeff_C_mul,coeff_X_mul]; cases i with
    | zero => simp [coeff_X_pow_mul']
    | succ i => rw [show i+1+1=i+2 by omega,coeff_X_pow_mul,coeff_derivative]; push_cast; ring
  have asProd (v : I → ℝ) : ((univ.val.map v).map (fun a => (X-C a : ℝ[X]))).prod=P v := by
    rw [Multiset.map_map]; rfl
  have roots (v : I → ℝ) : (P v).roots=univ.val.map v := by
    rw [←asProd,roots_multiset_prod_X_sub_C]
  refine ⟨form p sp,⟨?_,?_⟩,?_⟩
  · intro e; rw [form _ sp,form _ sq] at e
    have pol : P p=P q := by
      ext i; by_cases eq : i=n
      · subst i; rw [←deg p,(mon p).coeff_natDegree,deg p,←deg q,(mon q).coeff_natDegree]
      · have z := congrArg (fun h : ℝ[X] => h.coeff (i+1)) e
        rw [coeff,coeff] at z; exact mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast eq)) z
    rw [←roots,←roots,pol]
  · intro eq; have pol := congrArg (fun s : Multiset ℝ => (s.map (fun a => X-C a)).prod) eq
    rw [asProd,asProd] at pol; rw [form _ sp,form _ sq,pol]
  · intro i pi
    have zero : (P p).eval (p i)=0 := by
      dsimp only [P]; simp only [eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero (mem_univ i) (sub_self _)
    have d : (P p).derivative.eval (p i)=∏ j∈univ.erase i,(p i-p j) := by
      dsimp only [P]; rw [derivative_prod_finset]
      simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,eval_finsetSum,
        eval_prod,eval_sub,eval_X,eval_C]; apply sum_eq_single i
      · intro j _ ne; exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩) (sub_self _)
      · simp
    rw [form _ sp]; simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,zero,mul_zero,sub_zero,d,
      mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),pi.ne',false_or,prod_eq_zero_iff,
      mem_erase,mem_univ,and_true,sub_eq_zero]
    exact exists_congr fun j => and_congr_right fun _ => eq_comm

end MathlibExt.Probability
