/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset Set
open scoped BigOperators

/-- **An extra parity arm requires exactly two fewer probes than there are clock columns.**
The first clock has three possible tick counts $0,1,2$, the second the integers $0$ through
$n+2$ for any natural $n$. The row polynomials encode real weights at those column counts.
Suppose both marginals and the whole ordinary composition polynomial (exponent equal to the
sum of the counts) are known. Doubling just the first count and measuring at $n+1$ distinct
retentions strictly between zero and one identifies the table. For every prescribed set of
$n$ such retentions, two strictly positive tables agree in both marginals and ordinary
composition, and in the doubled arm agree **exactly** at the prescribed interior retentions.
No mass normalization is required; the alternatives have the same positive total.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the dependence of parity stability on degree
and retention. The finite doubled-probe threshold for dependent tick counts is proved here. -/
theorem doubled_parity_probe_threshold (n : ℕ) :
    let ordinary := fun a b c : ℝ[X] => a+X*b+X^2*c
    let doubled := fun (x : ℝ) (a b c : ℝ[X]) => a.eval x+x^2*b.eval x+x^4*c.eval x
    let box := fun p : ℝ[X] => p.natDegree≤n+2
    let same := fun (a b c A B C : ℝ[X]) => a+b+c=A+B+C ∧ a.eval 1=A.eval 1 ∧
      b.eval 1=B.eval 1 ∧ c.eval 1=C.eval 1 ∧ ordinary a b c=ordinary A B C
    (∀ (s : Finset ℝ),s.card=n+1 → (∀ x∈s,x∈Ioo (0:ℝ) 1) →
      ∀ a b c A B C,box a → box A → same a b c A B C →
        ((∀ x∈s,doubled x a b c=doubled x A B C) ↔ a=A ∧ b=B ∧ c=C)) ∧
      ∀ s : Finset ℝ,s.card=n → (∀ x∈s,x∈Ioo (0:ℝ) 1) → ∃ a b c A B C : ℝ[X],
        (∀ q∈[a,b,c,A,B,C],box q ∧ ∀ k≤n+2,0<q.coeff k) ∧ same a b c A B C ∧
          ∀ x∈Ioo (0:ℝ) 1,(doubled x a b c=doubled x A B C ↔ x∈s) := by
  classical
  intro ordinary doubled box same
  have separate (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : (x^2-1)*(x^2-x)≠0 := by
    have low := mul_lt_mul_of_pos_right hx.2 hx.1
    exact mul_ne_zero (by nlinarith only [low,hx.2]) (by nlinarith only [low])
  have delta (a b c A B C : ℝ[X]) (u : a-A=X*(c-C)) (v : b-B= -(1+X)*(c-C)) x :
      doubled x a b c-doubled x A B C=(x^2-1)*(x^2-x)*(c-C).eval x := by
    have e := congrArg (eval x) u; have f := congrArg (eval x) v
    simp only [eval_sub,eval_mul,eval_X,eval_neg,eval_add,eval_one] at e f ⊢
    dsimp only [doubled]; linear_combination e+x^2*f
  constructor
  · intro s count loc a b c A B C ba bA old; obtain ⟨col,_,_,m,diag⟩ := old
    dsimp only [ordinary] at diag
    have diff := (mul_eq_zero.mp (show
      (X-1)*((a-A)-X*(c-C))=0 by linear_combination X*col-diag)).resolve_left
      (X_sub_C_ne_zero (1:ℝ))
    have u := sub_eq_zero.mp diff
    have v : b-B= -(1+X)*(c-C) := by linear_combination col-u
    constructor
    · intro extra; by_cases z : c-C=0
      · rw [z,mul_zero] at u v; exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp v,sub_eq_zero.mp z⟩
      have deg : (c-C).natDegree+1≤n+2 := by
        rw [←natDegree_X_mul z,←u]; exact (natDegree_sub_le _ _).trans (max_le ba bA)
      let all := insert 1 s
      have ne : (1:ℝ)∉s := fun e => (loc _ e).2.false
      have roots : all.val⊆(c-C).roots := by
        intro x hx; apply (mem_roots z).mpr; change (c-C).eval x=0
        rcases mem_insert.mp hx with eq|xs
        · rw [eq,eval_sub,m,sub_self]
        · have t := delta _ _ _ _ _ _ u v x; rw [extra x xs,sub_self] at t
          exact (mul_eq_zero.mp t.symm).resolve_left (separate _ (loc x xs))
      have bad := card_le_degree_of_subset_roots roots; dsimp only [all] at bad
      rw [card_insert_of_notMem ne,count] at bad; omega
    · rintro ⟨rfl,rfl,rfl⟩ _ _; rfl
  · intro s count loc; let f : ℝ[X] := (X-1)*∏ z∈s,(X-C z)
    have d1 : (X-1 : ℝ[X]).natDegree≤1 := by compute_degree
    have df : f.natDegree≤n+1 := (natDegree_mul_le ..).trans (by
      have e := natDegree_prod_le s (fun z : ℝ => X-C z); simp only [natDegree_X_sub_C,sum_const,
        smul_eq_mul,mul_one,count] at e; omega)
    let a := X*f; let b := -(1+X)*f
    have da : box a := (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)
    have low : (-(1+X) : ℝ[X]).natDegree≤1 := by compute_degree
    have db : box b := (natDegree_mul_le ..).trans (by omega)
    let v := fun k => 1+|a.coeff k|+|b.coeff k|+|f.coeff k|
    let U : ℝ[X] := ∑ k∈range (n+3), C (v k)*X^k
    have dU : box U := natDegree_sum_le_of_forall_le _ _
      (fun i hi => by have l := mem_range.mp hi; dsimp only [v]; compute_degree; omega)
    have coeff k (hk : k≤n+2) : U.coeff k=v k := by
      dsimp only [U]; simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      rw [sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (by omega))]
    have fone : f.eval 1=0 := by simp [f]
    refine ⟨U+a,U+b,U+f,U,U,U,?_,?_,?_⟩
    · intro q mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      have g (a : ℝ[X]) (dp : box a) (sign : ∀ k≤n+2,-a.coeff k<v k) :
          box (U+a) ∧ ∀ k≤n+2,0<(U+a).coeff k := by
        refine ⟨(natDegree_add_le ..).trans (max_le dU dp),?_⟩
        intro k hk; rw [coeff_add,coeff _ hk]; linarith only [sign k hk]
      have positive k : 0<v k := by dsimp only [v]; positivity
      have Upos : box U ∧ ∀ k≤n+2,0<U.coeff k := ⟨dU,fun k hk => (coeff _ hk) ▸ positive k⟩
      rcases mem with eq|eq|eq|eq|eq|eq <;> subst q
      · apply g _ da; intro k _; dsimp only [v]
        linarith only [neg_le_abs (a.coeff k),abs_nonneg (b.coeff k),abs_nonneg (f.coeff k)]
      · apply g _ db; intro k _; dsimp only [v]
        linarith only [neg_le_abs (b.coeff k),abs_nonneg (a.coeff k),abs_nonneg (f.coeff k)]
      · apply g _ (df.trans (by omega)); intro k _; dsimp only [v]
        linarith only [neg_le_abs (f.coeff k),abs_nonneg (a.coeff k),abs_nonneg (b.coeff k)]
      all_goals exact Upos
    · dsimp only [same,ordinary,a,b]
      simp only [eval_add,eval_mul,eval_X,eval_neg,eval_one,fone,mul_zero,add_zero]
      exact ⟨by ring,True.intro,True.intro,True.intro,by ring⟩
    · intro x hx
      have d := delta (U+a) (U+b) (U+f) U U U (by simp only [add_sub_cancel_left,a])
        (by simp only [add_sub_cancel_left,b]) x
      rw [←sub_eq_zero,d,mul_eq_zero]
      simp only [separate x hx,false_or,add_sub_cancel_left,f,eval_mul,
        eval_sub,eval_one,eval_X,eval_prod,eval_C,mul_eq_zero,sub_eq_zero,ne_of_lt hx.2,false_or]
      rw [prod_eq_zero_iff]; constructor
      · rintro ⟨v,hv,e⟩; rw [←sub_eq_zero.mp e] at hv; exact hv
      · intro h; exact ⟨x,h,sub_self x⟩

end MathlibExt.Probability
