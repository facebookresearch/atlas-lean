/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open BooleanCube Finset

open scoped BigOperators

/-- **Random sign disagreement counts have covariance proportional to shared edges.**
Give each of $n$ vertices an independent fair sign. For two families of undirected two-vertex
edges, count the disagreements within each family. The means are half the respective edge
counts, and the centered product has mean one quarter of the number of common edges. Thus
the variance is one quarter of the edge count; distinct edges need not be vertex-disjoint.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.12, p. 62, asks for the expected directional and total
influences of a uniformly random sign table. For two arbitrary finite families of distinct
undirected edges on a finite vertex set, the exact covariance of their disagreement counts,
including edges meeting at a vertex, is proved here. -/
theorem random_sign_edge_count_covariance {n : ℕ} (A B : Finset (Finset (Fin n)))
    (ha : ∀ S ∈ A, S.card = 2) (hb : ∀ S ∈ B, S.card = 2) :
    let N := fun (F : Finset (Finset (Fin n))) (x : BoolCube n) =>
      ((F.filter fun S => cubeChi n S x= -1).card:ℝ)
    (𝔼 x,N A x)=A.card/2 ∧ (𝔼 x,N B x)=B.card/2 ∧
      (𝔼 x,(N A x-A.card/2)*(N B x-B.card/2))=(A ∩ B).card/4 ∧
      (𝔼 x,(N A x-A.card/2)^2)= (A.card:ℝ)/4 := by
  classical
  intro N
  let U := fun (F : Finset (Finset (Fin n))) x => ∑ S∈F,cubeChi n S x
  have form F x : N F x=F.card/2-U F x/2 := by
    dsimp only [N,U]; rw [←sum_boole]
    have one S : (if cubeChi n S x= -1 then (1:ℝ) else 0)=(1-cubeChi n S x)/2 := by
      rcases cubeChi_eq_one_or_neg_one S x with h|h <;> norm_num [h]
    simp_rw [one]; rw [←sum_div,sum_sub_distrib]; simp; ring
  have cf F T : boolFourierCoeff n (U F) T=if T∈F then 1 else 0 := by
    dsimp only [U]; rw [boolFourierCoeff_eq_sum_div_two_pow]; simp_rw [sum_mul]; rw [sum_comm]
    simp_rw [sum_cubeChi_mul_cubeChi_eq_ite]; rw [sum_ite_eq']; split_ifs <;> simp
  have avg F (hF : ∀ S∈F,S.card=2) : (𝔼 x,N F x)=F.card/2 := by
    simp_rw [form,expect_sub_distrib,Fintype.expect_const,←expect_div,
      expect_eq_boolFourierCoeff_empty,cf]
    have ne : ∅∉F := by intro e; simpa using hF ∅ e
    simp [ne]
  have cov F G : (𝔼 x,(N F x-F.card/2)*(N G x-G.card/2))= ((F ∩ G).card:ℝ)/4 := by
    have e x : (N F x-F.card/2)*(N G x-G.card/2)=U F x*U G x/4 := by rw [form,form]; ring
    simp_rw [e,←expect_div,expect_mul_eq_sum_boolFourierCoeff_mul,cf]; congr 1
    have t S : (if S∈F then (1:ℝ) else 0)*(if S∈G then 1 else 0)=if S∈F ∩ G then 1 else 0 := by
      simp only [mem_inter]; split_ifs <;> simp_all
    simp_rw [t]; rw [sum_boole]; simp only [filter_mem_eq_inter,univ_inter]
  refine ⟨avg A ha,avg B hb,cov A B,?_⟩; simpa only [sq,inter_self] using cov A A

end MathlibExt.Probability
