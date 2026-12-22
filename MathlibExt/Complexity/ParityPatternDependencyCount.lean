/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Walsh dependencies determine the exact masses of simultaneous parity sign patterns.**
For $k$ parity tests on the $n$-dimensional Boolean cube, a relation is a subfamily whose
product is identically one; let $R$ be the set of relations. Choose the input uniformly from the
cube. For prescribed signs $s_i\in\{-1,1\}$, the probability of matching all $k$ tests is
$2^{-k}\sum_{U\in R}\prod_{i\in U}s_i$. The pattern occurs for some input precisely when its
product on each relation is one; then its probability is $|R|/2^k$, and otherwise it is zero.
This holds even with empty or repeated labels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.43(a), p. 90, asks for the agreement probability of two
distinct parities. The exact joint masses for an arbitrary finite indexed family, expressed
through all its parity relations, and the attainability criterion for prescribed signs, are
proved here; labels need not be distinct or independent. -/
theorem parity_pattern_dependency_count {n k : ℕ} (A : Fin k → Finset (Fin n)) (s : Fin k → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    let R := (univ : Finset (Finset (Fin k))).filter fun U =>
      ∀ x : BoolCube n, (∏ i∈U,cubeChi n (A i) x)=1
    let fits := fun x : BoolCube n => ∀ i,cubeChi n (A i) x=s i
    let p := 𝔼 x,if fits x then (1:ℝ) else 0
    (p=∑ U∈R,(∏ i∈U,s i)/(2:ℝ)^k) ∧
      (p=(if ∀ U∈R,(∏ i∈U,s i)=1 then R.card/(2:ℝ)^k else 0)) ∧
      ((∃ x,fits x) ↔ ∀ U∈R,(∏ i∈U,s i)=1) := by
  classical
  intro R fits p
  let b := fun U (x : BoolCube n) => ∏ i∈U,cubeChi n (A i) x
  have avg (U : Finset (Fin k)) : (𝔼 x,b U x)=if U∈R then 1 else 0 := by
    by_cases h : U∈R
    · rw [ite_eq_left h]; simp only [(mem_filter.mp h).2,Fintype.expect_const,b]
    · rw [ite_eq_right h]; have missing : ¬∀ x,b U x=1 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      obtain ⟨z,ne⟩ := not_forall.mp missing
      have eq x : b U (cubeMul x z)=b U x*b U z := by simp [b,cubeChi_cubeMul,prod_mul_distrib]
      have v := expect_comp_cubeMul (b U) z; simp_rw [eq,←expect_mul] at v
      exact (mul_eq_zero.mp (show (𝔼 x,b U x)*(b U z-1)=0 by linarith only [v])).resolve_right
        (sub_ne_zero.mpr ne)
  have indicator x : (if fits x then (1:ℝ) else 0)=
      (∏ i : Fin k,(1+s i*cubeChi n (A i) x))/(2:ℝ)^k := by
    by_cases ok : fits x
    · rw [ite_eq_left ok]
      have two i : 1+s i*cubeChi n (A i) x=2 := by
        rw [ok i]; rcases hs i with e|e <;> norm_num [e]
      simp_rw [two]; simp
    · obtain ⟨j,ne⟩ := not_forall.mp ok; have zero : 1+s j*cubeChi n (A j) x=0 := by
        rcases hs j with e|e <;> rcases cubeChi_eq_one_or_neg_one (A j) x with h|h <;>
          first | solve | norm_num [e,h] at ne | norm_num [e,h]
      rw [ite_eq_right ok,prod_eq_zero (mem_univ j) zero,zero_div]
  have formula : p=∑ U∈R,(∏ i∈U,s i)/(2:ℝ)^k := by
    dsimp only [p]; simp_rw [indicator,prod_one_add,powerset_univ,prod_mul_distrib,
      ←expect_div,expect_sum_comm,←mul_expect]
    change (∑ U : Finset (Fin k),(∏ i∈U,s i)*(𝔼 x,b U x))/_=_
    simp_rw [avg,mul_ite,mul_one,mul_zero]; rw [←sum_filter]; simp [sum_div]
  have compat x (f : fits x) U (h : U∈R) : (∏ i∈U,s i)=1 := by
    change ∀ i,cubeChi n (A i) x=s i at f; simp_rw [←f]
    exact (mem_filter.mp h).2 x
  have positive (all : ∀ U∈R,(∏ i∈U,s i)=1) : 0<p := by
    rw [formula]; simp_rw [sum_congr rfl (fun U h =>
      show (∏ i∈U,s i)/(2:ℝ)^k=1/(2:ℝ)^k by rw [all U h]),sum_const,nsmul_eq_mul]
    have nr : R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩; positivity
  have exists_iff : (∃ x,fits x) ↔ ∀ U∈R,(∏ i∈U,s i)=1 := by
    constructor
    · rintro ⟨x,h⟩; exact compat x h
    · intro h; by_contra! no; have z : p=0 := by dsimp [p]; simp [no]
      exact (positive h).ne' z
  refine ⟨formula,?_,exists_iff⟩; split_ifs with all
  · rw [formula,←sum_div]; congr 1; rw [sum_congr rfl (fun U h => all U h)]; simp
  · have no := mt exists_iff.mp all; push Not at no; dsimp only [p]; simp [no]

end BooleanCube
