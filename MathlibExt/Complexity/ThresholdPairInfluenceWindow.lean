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

/-- **The influence gap of two positive threshold weights is the mass of a half-open window.**
Give two fair independent signs weights $a\ge b\ge0$, with an independent residual score
computed on the remaining fair bits. Accept a nonnegative total, including ties. The first
influence minus the second equals the probability that the residual belongs to
$[-(a-b),a-b)$. Consequently the ranking is strict precisely if some residual is in this
window; a strict weight ordering alone need not make the influences distinct.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.3, p. 134, asks for ordering influences by coefficient
magnitude in a linear threshold rule. Accepting a tie is the sign convention
$\operatorname{sgn}(0)=1$ of §5.1, p. 113. The exact gap for two nonnegative coefficients and
the half-open residual-score window for strict ordering are proved here. -/
theorem threshold_pair_influence_window {n : ℕ} (s : BoolCube n → ℝ) (a b : ℝ)
    (hb : 0 ≤ b) (ab : b ≤ a) :
    let F := fun x (u v : Bool) => decide (0≤s x+a*cubeVal u+b*cubeVal v)
    let p := fun x u v => if F x u v≠F x (!u) v then (1:ℝ) else 0
    let q := fun x u v => if F x u v≠F x u (!v) then (1:ℝ) else 0
    let I := fun (g : BoolCube n → Bool → Bool → ℝ) => 𝔼 x,𝔼 u,𝔼 v,g x u v
    let A := univ.filter fun x => s x∈Set.Ico (-(a-b)) (a-b)
    I p-I q=(A.card:ℝ)/(2:ℝ)^n ∧ (I q<I p ↔ A.Nonempty) := by
  classical
  intro F p q I A
  let f := fun x (u v : Bool) => if F x u v then (1:ℝ) else 0
  have first x v : f x false v≤f x true v := by
    dsimp only [f,F]; split_ifs <;> simp_all [cubeVal]; linarith
  have second x u : f x u false≤f x u true := by
    dsimp only [f,F]; split_ifs <;> simp_all [cubeVal]; linarith
  have pi x u v : p x u v=f x true v-f x false v := by
    have h := first x v; cases u <;> cases e : F x true v <;> cases k : F x false v <;>
      simp [p,f,e,k] at * <;> linarith
  have qi x u v : q x u v=f x u true-f x u false := by
    have h := second x u; cases v <;> cases e : F x u true <;> cases k : F x u false <;>
      simp [q,f,e,k] at * <;> linarith
  have localGap x : (𝔼 u,𝔼 v,p x u v)-(𝔼 u,𝔼 v,q x u v)=if x∈A then 1 else 0 := by
    simp_rw [pi,qi]; simp only [expect,card_univ,Fintype.card_bool,
      NNRat.smul_def,Fintype.sum_bool]; push_cast
    have middle : f x true false-f x false true=if x∈A then 1 else 0 := by
      dsimp only [A,f,F]; simp only [cubeVal_true,cubeVal_false,mul_one,mul_neg_one,
        decide_eq_true_eq,mem_filter,mem_univ,true_and,Set.mem_Ico]
      split_ifs <;> simp_all <;> linarith
    linear_combination middle
  have eq : I p-I q=(A.card:ℝ)/(2:ℝ)^n := by
    dsimp only [I]; rw [←expect_sub_distrib]; simp_rw [localGap]; rw [expect_eq_sum_div_two_pow]
    simp
  refine ⟨eq,?_⟩; rw [←sub_pos,eq,div_pos_iff_of_pos_right (by positivity),Nat.cast_pos,card_pos]

end BooleanCube
