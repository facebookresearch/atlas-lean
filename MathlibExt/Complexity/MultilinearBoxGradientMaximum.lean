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

/-- **The weighted gradient size of a multilinear extension is maximized at a cube vertex.**
The slope in one coordinate is half the difference between the two endpoint evaluations.
Throughout the box the entire slope vector is an average of vertex half-differences under
one independent sign law. For nonnegative coordinate weights the maximum weighted sum of
absolute slopes therefore equals the finite maximum at the vertices, and is attained.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.4, p. 35, asks for the independent-bit expectation
representation of the multilinear extension. The simultaneous interpolation of its coordinate
slopes and the sharp maximum of their weighted absolute sum over the box, identified by vertex
half-differences, are proved here. -/
theorem multilinear_box_gradient_maximum {n : ℕ} (f : BoolCube n → ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    let F := fun (u : Fin n → ℝ) => ∑ S,boolFourierCoeff n f S*(∏ i∈S,u i)
    let slope := fun u i => (F (Function.update u i 1)-F (Function.update u i (-1)))/2
    let d := fun x i => cubeVal (x i)*(f x-f (flipCoord x i))/2
    let p := fun (u : Fin n → ℝ) (x : BoolCube n) => ∏ i,(1+u i*cubeVal (x i))/2
    let box := fun u : Fin n → ℝ => ∀ i,|u i|≤1
    (∀ u i,slope u i=∑ x,p u x*d x i) ∧ ∃ z : BoolCube n,
      IsGreatest {a : ℝ | ∃ u,box u ∧ (∑ i,w i*|slope u i|)=a} (∑ i,w i*|d z i|) := by
  classical
  intro F slope d p box
  have moment u S : (∑ x,p u x*cubeChi n S x)=∏ i∈S,u i := by
    have chi x : cubeChi n S x=∏ i,if i∈S then cubeVal (x i) else 1 := by simp [cubeChi]
    dsimp only [p]; simp_rw [chi,←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i (b : Bool) =>
      ((1+u i*cubeVal b)/2)*(if i∈S then cubeVal b else 1))]
    have bit i : (∑ b : Bool,((1+u i*cubeVal b)/2)*(if i∈S then cubeVal b else 1))=
        if i∈S then u i else 1 := by
      by_cases h : i∈S <;> simp [h] <;> ring
    simp_rw [bit]; simp
  have law u : (∑ x,p u x)=1 := by simpa using moment u ∅
  have pos u (hu : box u) x : 0≤p u x := by
    apply prod_nonneg; intro i _; cases e : x i <;> simp <;>
      linarith only [(abs_le.mp (hu i)).1,(abs_le.mp (hu i)).2]
  have prodU (u : Fin n → ℝ) i b S : (∏ j∈S,Function.update u i b j)=
      if i∈S then b*(∏ j∈S.erase i,u j) else ∏ j∈S,u j := by
    split_ifs with hi
    · rw [←mul_prod_erase S _ hi,Function.update_self]; congr 1
      apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
    · apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  have form u i : slope u i=∑ S,if i∈S then boolFourierCoeff n f S*(∏ j∈S.erase i,u j) else 0 := by
    dsimp only [slope,F]; rw [←sum_sub_distrib,sum_div]; apply sum_congr rfl; intro S _
    rw [prodU,prodU]; split_ifs <;> ring
  have ds x i : d x i=∑ S,if i∈S then boolFourierCoeff n f S*cubeChi n (S.erase i) x else 0 := by
    dsimp only [d]; rw [←sum_boolFourierCoeff_mul_cubeChi f x,
      ←sum_boolFourierCoeff_mul_cubeChi f (flipCoord x i),←sum_sub_distrib,mul_sum,sum_div]
    apply sum_congr rfl; intro S _; rw [cubeChi_flipCoord]; split_ifs with hi
    · rw [show cubeChi n S x=cubeVal (x i)*cubeChi n (S.erase i) x from
        (mul_prod_erase S _ hi).symm]
      linear_combination (boolFourierCoeff n f S*cubeChi n (S.erase i) x)*(cubeVal_mul_self (x i))
    · ring
  have avg u i : slope u i=∑ x,p u x*d x i := by
    simp_rw [ds,mul_sum]; rw [sum_comm,form]; apply sum_congr rfl; intro S _; split_ifs with hi
    · rw [←moment]; simp_rw [mul_sum]; apply sum_congr rfl; intro x _; ring
    · simp
  obtain ⟨z,_,maxi⟩ := exists_max_image univ (fun x => ∑ i,w i*|d x i|) univ_nonempty
  have atZ i : slope (fun j => cubeVal (z j)) i=d z i := by rw [form,ds]; rfl
  refine ⟨avg,z,⟨⟨fun j => cubeVal (z j),fun i => (abs_cubeVal (z i)).le,by simp_rw [atZ]⟩,?_⟩⟩
  rintro _ ⟨u,hu,rfl⟩; have bd i : |slope u i|≤∑ x,p u x*|d x i| := by
    rw [avg]; exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl (fun x _ => by
      rw [abs_mul,abs_of_nonneg (pos u hu x)]))
  calc _ ≤ ∑ i,w i*(∑ x,p u x*|d x i|) :=
         sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bd i) (hw i))
       _ = ∑ x,p u x*(∑ i,w i*|d x i|) := by
         simp_rw [mul_sum]; rw [sum_comm]
         exact sum_congr rfl (fun x _ => sum_congr rfl fun i _ => by ring)
       _ ≤ ∑ x,p u x*(∑ i,w i*|d z i|) :=
         sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (maxi x hx) (pos u hu x))
       _ = _ := by rw [←sum_mul,law,one_mul]

end BooleanCube
