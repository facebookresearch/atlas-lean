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
open Finset
open scoped BigOperators

/-- **Sharp independent-pair spread at prescribed ordered atom masses.**
For $n\ge2$ ordered real scores $x_i$ with positive masses $w_i$ of sum one, let $G$
be the expected absolute difference of two iid scores and $V$ their variance. Put
$R_i=2\sum_{j < i}w_j+w_i-1$. Then $G^2\le(4/3)V(1-\sum_iw_i^3)$, with equality
exactly when the centered scores are proportional to $R_i$. The exact slack is a
positive multiple of the squared projection residual. No equal-spacing assumption on
the scores, or equality of the masses, is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks how pairwise disagreement of independent
signs relates to their variance. The sharp mean absolute pair-distance at fixed ordered masses
and its extremizing scores are proved here. -/
theorem ordered_mass_gini_gap (n : ℕ) (hn : 2 ≤ n) (w x : ℕ → ℝ) (pw : ∀ i < n, 0 < w i)
    (unit : (∑ i ∈ range n, w i) = 1) (ord : Monotone x) :
    let E := fun f : ℕ → ℝ => ∑ i∈range n,w i*f i
    let R := fun i => 2*(∑ j∈range i,w j)+w i-1
    let m := E x; let V := E (fun i => (x i-m)^2)
    let G := E (fun i => E (fun j => |x i-x j|))
    let B := (1-∑ i∈range n,(w i)^3)/3
    0<B ∧ G^2≤4*B*V ∧ 4*B*V-G^2=4*B*E (fun i => (x i-m-(G/(2*B))*R i)^2) ∧
      (G^2=4*B*V ↔ ∃ c : ℝ,∀ i<n,x i-m=c*R i) := by
  intro E R m V G B
  let F := fun k => ∑ j∈range k,w j
  have add k : F (k+1)=F k+w k := sum_range_succ ..
  have moments k : (∑ i∈range k,w i*R i)=F k^2-F k ∧
      3*(∑ i∈range k,w i*(R i)^2)+(∑ i∈range k,(w i)^3)=4*(F k)^3-6*(F k)^2+3*F k := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ,sum_range_succ,add]
      have e : R k=2*F k+w k-1 := rfl
      constructor <;> rw [e] <;> nlinarith only [ih.1,ih.2]
  have e := moments n; change F n=1 at unit; rw [unit] at e
  have zero : E R=0 := by change (∑ i∈range n,w i*R i)=0; linarith only [e.1]
  have ss : E (fun i => (R i)^2)=B := by dsimp only [E,B]; linarith only [e.2]
  have posB : 0<B := by
    rw [←ss]; have p := pw 0 (by omega); have s := pw 1 (by omega)
    have bound : w 0+w 1≤F n := by
      convert sum_le_sum_of_subset_of_nonneg (s := range 2) (range_mono hn)
        (fun i hi _ => (pw i (mem_range.mp hi)).le) using 1; simp [sum_range_succ]
    have neg : R 0<0 := by dsimp only [R]; simp; linarith only [s,bound,unit]
    exact sum_pos' (fun i hi => mul_nonneg (pw i (mem_range.mp hi)).le (sq_nonneg _))
      ⟨0,mem_range.mpr (by omega),mul_pos p (sq_pos_of_ne_zero neg.ne)⟩
  let s := fun i j : ℕ => if j < i then (1:ℝ) else if i=j then 0 else -1
  have anti i j : s i j= -s j i := by dsimp only [s]; split_ifs <;> first | omega | norm_num
  have row i (hi : i<n) : E (s i)=R i := by
    have v j : w j*s i j=2*(if j < i then w j else 0)+(if j=i then w i else 0)-w j := by
      dsimp only [s]; split_ifs <;> grind
    dsimp only [E]; simp_rw [v,sum_sub_distrib,sum_add_distrib,←mul_sum]; rw [←sum_filter]
    have filter : (range n).filter (fun j => j < i)=range i := by ext j; simp; omega
    rw [filter,sum_ite_eq',ite_eq_left (mem_range.mpr hi)]; change _-F n=R i; rw [unit]
  have pair i j : |x i-x j|=(x i-x j)*s i j := by
    rcases lt_trichotomy j i with lt|eq|gt
    · rw [abs_of_nonneg (sub_nonneg.mpr (ord lt.le))]; simp [s,lt]
    · simp [eq]
    · rw [abs_of_nonpos (sub_nonpos.mpr (ord gt.le))]; simp [s,gt.not_gt,gt.ne]
  let Z := ∑ i∈range n,w i*x i*R i
  have J : (∑ i∈range n,∑ j∈range n,w i*x i*(w j*s i j))=Z := by
    apply sum_congr rfl; intro i hi; rw [←mul_sum]
    exact congrArg (w i*x i*·) (row i (mem_range.mp hi))
  have g : G=2*Z := by
    dsimp only [G,E]; simp_rw [pair,mul_sum]
    have each i j : w i*(w j*((x i-x j)*s i j))=w i*x i*(w j*s i j)+w j*x j*(w i*s j i) := by
      rw [anti j i]; ring
    simp_rw [each,sum_add_distrib]; rw [J,sum_comm,J]; ring
  let c := G/(2*B); have cB : c*(2*B)=G := div_mul_cancel₀ _ (mul_pos two_pos posB).ne'
  have cov : E (fun i => (x i-m)*R i)=Z := by
    dsimp only [E]; have v i : w i*((x i-m)*R i)=w i*x i*R i-m*(w i*R i) := by ring
    simp_rw [v,sum_sub_distrib,←mul_sum]; change Z-m*E R=Z; rw [zero]; ring
  let res := fun i => x i-m-c*R i
  have expand : E (fun i => (res i)^2)=V-2*c*Z+c^2*B := by
    have cell i : w i*(res i)^2=w i*(x i-m)^2-2*c*(w i*((x i-m)*R i))+c^2*(w i*(R i)^2) := by
      dsimp only [res]; ring
    dsimp only [E]; simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum]; rw [←cov,←ss]
  have key : 4*B*V-G^2=4*B*E (fun i => (res i)^2) := by
    rw [expand]; nlinarith only [congrArg (fun t : ℝ => t^2) cB,congrArg (fun t : ℝ => 4*B*c*t) g,
      congrArg (fun t : ℝ => 4*B*c*t) cB]
  have nn i (hi : i∈range n) := mul_nonneg (pw i (mem_range.mp hi)).le (sq_nonneg (res i))
  have ge : G^2≤4*B*V := by
    apply sub_nonneg.mp; rw [key]; exact mul_nonneg (by positivity) (sum_nonneg nn)
  refine ⟨posB,ge,key,⟨?_,?_⟩⟩
  · intro tie; rw [tie,sub_self] at key
    have z := (mul_eq_zero.mp key.symm).resolve_left (by positivity)
    refine ⟨c,fun i hi => ?_⟩; have h := (sum_eq_zero_iff_of_nonneg nn).mp z i (mem_range.mpr hi)
    have zz := (mul_eq_zero.mp h).resolve_left (pw _ hi).ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zz)
  · rintro ⟨t,ht⟩; have v : V=t^2*B := by
      rw [←ss]; dsimp only [V,E]; rw [mul_sum]; apply sum_congr rfl
      intro i hi; rw [ht _ (mem_range.mp hi)]; ring
    have zz : Z=t*B := by
      rw [←cov,←ss]; dsimp only [E]; rw [mul_sum]; apply sum_congr rfl
      intro i hi; rw [ht _ (mem_range.mp hi)]; ring
    rw [g,zz,v]; ring

end MathlibExt.Probability
