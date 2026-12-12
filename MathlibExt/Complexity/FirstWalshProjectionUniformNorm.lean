/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The uniform norm of first-level projection is the mean absolute sum of fair signs.**
Write $L$ for the average of $|2j-n|$ with weights $2^{-n}\binom nj$. For every cube score of
magnitude at most one, the absolute first-level projection is bounded by $L$ at each input.
A majority labeling attains the bound at the all-true input. The formula gives zero when
there are no coordinates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.8, p. 271, asks for bounds on degree-cutoff projections in
finite Lp norms. The sharp uniform norm for projection onto degree exactly one, its binomial
value and a maximizing sign table are proved here, not attributed to that exercise. -/
theorem first_walsh_projection_uniform_norm (n : ℕ) :
    let P := fun (f : BoolCube n → ℝ) (x : BoolCube n) =>
      ∑ i : Fin n,boolFourierCoeff n f {i}*cubeVal (x i)
    let K := fun y : BoolCube n => ∑ i,cubeVal (y i)
    let L := (∑ j∈range (n+1),(n.choose j:ℝ)*|2*(j:ℝ)-n|)/(2:ℝ)^n
    (𝔼 y,|K y|)=L ∧ P (fun y => if 0≤K y then 1 else -1) (fun _ => true)=L ∧
      IsGreatest {a : ℝ | ∃ (f : BoolCube n → ℝ) (x : BoolCube n),(∀ y,|f y|≤1) ∧ |P f x|=a} L := by
  classical
  intro P K L
  let E : Finset (Fin n) ≃ BoolCube n :=
    { toFun := fun S i => decide (i∈S), invFun := fun y => univ.filter fun i => y i=true
      left_inv := fun S => by ext i; simp, right_inv := fun y => by funext i; simp }
  have counts S : K (E S)=2*(S.card:ℝ)-n := by
    have bit i : cubeVal (E S i)=2*(if i∈S then (1:ℝ) else 0)-1 := by
      by_cases e : i∈S <;> norm_num [E,e]
    dsimp only [K]; simp_rw [bit,sum_sub_distrib,←mul_sum]; simp
  have val : (𝔼 y,|K y|)=L := by
    rw [expect_eq_sum_div_two_pow,←E.sum_comp]; simp_rw [counts]; dsimp only [L]; congr 1
    rw [←powerset_univ,sum_powerset_apply_card (fun j => |2*(j:ℝ)-n|)]; simp [nsmul_eq_mul]
  have form f x : P f x=𝔼 y,f y*(∑ i,cubeVal (y i)*cubeVal (x i)) := by
    dsimp only [P]
    simp_rw [boolFourierCoeff_eq_expect,cubeChi_singleton,expect_mul,←expect_sum_comm]
    apply expect_congr rfl; intro y _; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have atTop : P (fun y => if 0≤K y then 1 else -1) (fun _ => true)=L := by
    rw [form,←val]; apply expect_congr rfl; intro y _
    simp only [cubeVal_true,mul_one]; change (if 0≤K y then _ else _)*K y=_
    split_ifs with z <;> simp [abs_of_nonneg,abs_of_neg,z,lt_of_not_ge]
  refine ⟨val,atTop,⟨⟨(fun y => if 0≤K y then 1 else -1),(fun _ => true),fun y => ?_,?_⟩,?_⟩⟩
  · change |if 0≤K y then (1:ℝ) else -1|≤1
    split_ifs <;> norm_num
  · rw [atTop,abs_of_nonneg (val ▸ expect_nonneg fun _ _ => abs_nonneg _)]
  · rintro a ⟨f,x,bound,rfl⟩; let tr := fun y : BoolCube n => fun i => (y i == x i)
    have inv : Function.Involutive tr := by
      intro y; funext i; dsimp [tr]; cases y i <;> cases x i <;> rfl
    have bit y i : cubeVal (tr y i)=cubeVal (y i)*cubeVal (x i) := by
      dsimp [tr]; cases y i <;> cases x i <;> norm_num
    rw [form,←val,←Fintype.expect_bijective tr inv.bijective (fun y => |K (tr y)|)
      (fun y => |K y|) (fun _ => rfl)]
    apply (abs_expect_le univ _).trans; apply expect_le_expect; intro y _
    rw [abs_mul]; dsimp only [K]; simp_rw [bit]
    exact mul_le_of_le_one_left (abs_nonneg _) (bound y)

end BooleanCube
