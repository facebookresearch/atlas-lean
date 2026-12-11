/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A finite product interaction has a sharp row norm depending on the observed atom masses.**
At coordinates in $S$ center evaluation by subtracting the local average; at other
coordinates average. On unit-bounded tables the resulting component evaluated at $x$ has
largest absolute value $\prod_{i\in S}2(1-p_i(x_i))$. A sign table attains it.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.19, p. 237, asks for the uniform bound 2^|S| on one
orthogonal component in a finite product space. The sharp row norm for the component written as
a product of centered point evaluations and marginal averages, its maximizing sign table and the
extension to nonidentical coordinate laws are proved here. -/
theorem product_interaction_row_norm {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    [DecidableEq Ω] (p : ι → Ω → ℝ) (nonneg : ∀ i a, 0 ≤ p i a) (mass : ∀ i, (∑ a, p i a) = 1)
    (S : Finset ι) (x : ι → Ω) :
    let W := fun i a => if i∈S then (if x i=a then 1 else 0)-p i a else p i a
    let K := fun y : ι → Ω => ∏ i,W i (y i)
    let F := fun h : (ι → Ω) → ℝ => ∑ y,K y*h y
    let R := ∏ i∈S,2*(1-p i (x i))
    (∑ y,|K y|)=R ∧ F (fun y => if 0≤K y then 1 else -1)=R ∧
      IsGreatest {r : ℝ | ∃ h,(∀ y,|h y|≤1) ∧ |F h|=r} R ∧ R≤2^S.card ∧
      ∀ h,F h=∑ T∈S.powerset,(-1:ℝ)^(S \ T).card *
        ∑ y : ι → Ω, ((∏ i∈T,if x i=y i then (1:ℝ) else 0) *
          (∏ i∈S \ T,p i (y i))*(∏ i∈Sᶜ,p i (y i)))*h y := by
  classical
  intro W K F R
  have le i a : p i a≤1 := mass i ▸ single_le_sum (fun z _ => nonneg i z) (mem_univ a)
  have row i : (∑ a,|W i a|)=if i∈S then 2*(1-p i (x i)) else 1 := by
    by_cases mem : i∈S
    · rw [ite_eq_left mem]; have atx : |W i (x i)|=1-p i (x i) := by
        simp [W,mem,abs_of_nonneg (sub_nonneg.mpr (le ..))]
      have other a (ha : a≠x i) : |W i a|=p i a := by
        simp [W,mem,Ne.symm ha,abs_of_nonneg (nonneg ..)]
      rw [←sum_erase_add _ _ (mem_univ (x i)),atx]
      have eq := sum_erase_add univ (p i) (mem_univ (x i))
      rw [sum_congr rfl (fun a ha => other a (ne_of_mem_erase ha))]; linarith only [eq,mass i]
    · simp [W,mem,abs_of_nonneg (nonneg ..),mass]
  have norm : (∑ y,|K y|)=R := by
    dsimp only [K,R]; simp_rw [Finset.abs_prod]
    rw [←Fintype.prod_sum (fun i a => |W i a|)]; simp_rw [row]; simp
  have hit : F (fun y => if 0≤K y then 1 else -1)=R := by
    rw [←norm]; apply sum_congr rfl; intro y _; by_cases h : 0≤K y
    · simp [h,abs_of_nonneg h]
    · simp [h,abs_of_neg (lt_of_not_ge h)]
  refine ⟨norm,hit,⟨⟨fun y => if 0≤K y then 1 else -1,?_,?_⟩,?_⟩,?_,?_⟩
  · intro y; dsimp only; split_ifs <;> norm_num
  · rw [hit,abs_of_nonneg (norm ▸ sum_nonneg (fun _ _ => abs_nonneg _))]
  · rintro _ ⟨h,b,rfl⟩; rw [←norm]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (b y))
  · dsimp only [R]; rw [←prod_const (s := S) (b := (2:ℝ))]
    have compare (T : Finset ι) : (∏ i∈T,2*(1-p i (x i))) ≤ ∏ _i∈T,(2:ℝ) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        rw [prod_insert hi,prod_insert hi]
        exact mul_le_mul (by linarith only [nonneg i (x i)]) ih
          (prod_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (le ..))) (by norm_num)
    exact compare S
  · intro h; dsimp only [F]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro y _
    dsimp only [K]; rw [←prod_mul_prod_compl S]
    let pt := fun i => if x i=y i then (1:ℝ) else 0
    have inside : (∏ i∈S,W i (y i))=∏ i∈S,(pt i + -p i (y i)) :=
      prod_congr rfl (fun i hi => by simp [W,hi,pt,sub_eq_add_neg])
    have outside : (∏ i∈Sᶜ,W i (y i))=∏ i∈Sᶜ,p i (y i) :=
      prod_congr rfl (fun i hi => by simp [W,mem_compl.mp hi])
    rw [inside,outside,prod_add,sum_mul,sum_mul]; apply sum_congr rfl; intro T _
    rw [prod_neg]; dsimp only [pt]; ring

end BooleanCube
