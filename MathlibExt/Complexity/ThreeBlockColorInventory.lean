/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **A two-color block census can miss disjoint panel laws even across every paint bias.**
Take positive integer $N$ and a finite collection of unordered triples of positive block sizes
summing to $N$. The panel law assigns nonnegative masses of sum one to these triples. Color each
block red independently with probability $0<p<1$, and record only total red size. At a single
$p\ne1/2$, two laws give exactly the same distribution if and only if their expected number of
blocks of each size agrees. There are disjoint laws on triples summing to fifteen which give the
same totals for every bias. In a separate independent three-color survey with all three color
probabilities $u,t,1-u-t$ with $u,t>0$ and $u+t<1$, giving the three positive totals without
naming their colors uniquely recovers the unordered law. The algebraic comparison also permits
arbitrary real weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent draws on a finite space
with positive masses. The block-coloring information comparison is proved here. -/
theorem three_block_color_inventory {I : Type} [Fintype I] (N : ℕ)
    (a b c : I → ℕ) (positive : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i)
    (total : ∀ i, a i + b i + c i = N) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (bias : p ≠ 1 / 2)
    (w W : I → ℝ) :
    let count := fun (i : I) (k : ℕ) => (([a i,b i,c i].count k : ℕ) : ℝ)
    let inv := fun (v : I → ℝ) k => ∑ i,v i*count i k
    let R := fun (v : I → ℝ) (s : ℝ) k =>
      ∑ i,v i*((if k=0 then (1-s)^3 else 0)+(if k=N then s^3 else 0)+
        s*(1-s)^2*count i k+s^2*(1-s)*count i (N-k))
    let key := fun i => ({a i,b i,c i} : Multiset ℕ)
    let C := fun (v : I → ℝ) (u t : ℝ) (m : Multiset ℕ) =>
      ∑ i,if key i=m then v i*(6*u*t*(1-u-t)) else 0
    ((∀ k≤N,R w p k=R W p k) ↔ ∀ k,inv w k=inv W k) ∧
      (∀ u t : ℝ,0<u → 0<t → u+t<1 → ((∀ m,C w u t m=C W u t m) ↔
        ∀ m : Multiset ℕ,(∑ i,if key i=m then w i else 0)=∑ i,if key i=m then W i else 0)) ∧
      (let row : Fin 3 → List ℕ := ![[8,1,6],[3,5,7],[4,9,2]]
       let col : Fin 3 → List ℕ := ![[8,3,4],[1,5,9],[6,7,2]]
       (∀ i j, ¬(row i).Perm (col j)) ∧ ∀ k, (∑ i,(row i).count k)=∑ i,(col i).count k) := by
  classical
  intro count inv R key C
  have outside i k (v : k=0 ∨ N≤k) : count i k=0 := by
    have z := positive i; have sum := total i; have na : k≠a i := by omega
    have nb : k≠b i := by omega
    have nc : k≠c i := by omega
    dsimp only [count]; simp [na.symm,nb.symm,nc.symm]
  have expr v s k : R v s k=(∑ i,v i)*((if k=0 then (1-s)^3 else 0)+(if k=N then s^3 else 0))+
      s*(1-s)^2*inv v k+s^2*(1-s)*inv v (N-k) := by
    let u := (if k=0 then (1-s)^3 else 0)+(if k=N then s^3 else 0)
    have id i : v i*(u+s*(1-s)^2*count i k+s^2*(1-s)*count i (N-k))=
        v i*u+s*(1-s)^2*(v i*count i k)+s^2*(1-s)*(v i*count i (N-k)) := by ring
    dsimp only [R,inv]; change (∑ i,v i*(u+_+_))=_
    simp_rw [id,sum_add_distrib,←sum_mul,←mul_sum]; rfl
  have sumInv v : (∑ k∈range (N+1),inv v k)=3*∑ i,v i := by
    dsimp only [inv]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro i _
    rw [←mul_sum]; have h := total i
    have ones (z : ℕ) (hz : z≤N) : (∑ k∈range (N+1),if z=k then (1:ℝ) else 0)=1 := by simp [hz]
    have each k : count i k=(if a i=k then 1 else 0)+(if b i=k then 1 else 0)+(if c i=k then 1
      else 0) := by
      dsimp only [count]; simp [List.count_cons,beq_iff_eq]; split_ifs <;> norm_num
    simp_rw [each,sum_add_distrib,ones _ (show a i≤N by omega),ones _ (show b i≤N by omega),
      ones _ (show c i≤N by omega)]
    ring
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro h
    have lin k (pk : 0<k) (kN : k<N) : (1-p)*(inv w k-inv W k)+p*(inv w (N-k)-inv W (N-k))=0 := by
      have z := h k kN.le
      simp only [expr,ite_eq_right pk.ne',ite_eq_right kN.ne,zero_add,mul_zero] at z
      apply mul_left_cancel₀ (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'; linear_combination z
    intro k; by_cases l : 0<k ∧ k<N
    · have u := lin k l.1 l.2; have z := lin (N-k) (by omega) (by omega)
      rw [show N-(N-k)=k by omega] at z
      have prod : (1-2*p)*(inv w k-inv W k)=0 := by linear_combination (1-p)*u-p*z
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
        (by intro e; apply bias; linarith only [e]))
    · have out : k=0 ∨ N≤k := by omega
      simp only [inv,fun i => outside i k out,mul_zero,sum_const_zero]
  · intro eq k _; have sum := sum_congr (s₁ := range (N+1)) rfl fun k _ => eq k
    rw [sumInv,sumInv] at sum
    rw [expr,expr,eq k,eq (N-k),mul_left_cancel₀ (by norm_num : (3:ℝ)≠0) sum]
  · intro u t pu pt sum; let v := 6*u*t*(1-u-t); have pv : 0<v := by
      dsimp only [v]; exact mul_pos (by positivity) (by linarith)
    have read (w : I → ℝ) m : C w u t m=(∑ i,if key i=m then w i else 0)*v := by
      dsimp only [C]; rw [sum_mul]; apply sum_congr rfl; intro i _; split_ifs <;> simp [v]
    simp_rw [read]
    exact ⟨fun eq m => mul_right_cancel₀ pv.ne' (eq m),fun eq m => congrArg (·*v) (eq m)⟩
  · intro row col; constructor
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro k; simp [row,col,Fin.sum_univ_succ,List.count_cons]; omega

end MathlibExt.Probability
