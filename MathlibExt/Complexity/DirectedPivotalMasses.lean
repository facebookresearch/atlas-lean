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

/-- **Either output sign sees half the pivotal mass of a coordinate.**
Under uniform cube input and a sign-valued rule, record an outgoing flip at $x$ whenever
it changes the output. For each sign $b$ the probability that such a flip in direction $i$
starts at label $b$ is half its influence. The mean number of outgoing pivotal directions
starting at $b$ is half the total influence. A test on their endpoints can equivalently
be averaged from the opposite side by transporting the test across the flip.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.10, p. 61, asks for the one-sided pivotal probability and the
total-influence identity for a uniform sign table. The requested identities and the more general
equality with arbitrary real edge tests transported across each flip are proved here. -/
theorem directed_pivotal_masses {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    let d := fun (i : Fin n) x => f x=b ∧ f (flipCoord x i) ≠ f x
    (∀ i (g : BoolCube n → ℝ), (𝔼 x,if d i x then g x else 0)=
      (𝔼 x,if f x= -b ∧ f (flipCoord x i) ≠ f x then g (flipCoord x i) else 0)) ∧
      (∀ i, (𝔼 x,if d i x then (1:ℝ) else 0)=boolInfluence f i/2) ∧
      (𝔼 x,((univ.filter (fun i => d i x)).card:ℝ))=boolTotalInfluence f/2 := by
  classical
  intro d
  have signs x : f x=b ∨ f x= -b := by rcases hb with rfl|rfl <;> simpa [or_comm] using hf x
  have nz : b≠ -b := by rcases hb with rfl|rfl <;> norm_num
  have trans i (g : BoolCube n → ℝ) : (𝔼 x,if d i x then g x else 0)=
      (𝔼 x,if f x= -b ∧ f (flipCoord x i) ≠ f x then g (flipCoord x i) else 0) := by
    rw [←expect_comp_flipCoord (fun x => if d i x then g x else 0) i]
    apply expect_congr rfl; intro x _; dsimp only [d]; rw [flipCoord_flipCoord]
    rcases signs x with h|h <;> rcases signs (flipCoord x i) with e|e <;> simp [h,e,nz,nz.symm]
  have half i : (𝔼 x,if d i x then (1:ℝ) else 0)=boolInfluence f i/2 := by
    rw [boolInfluence_eq_expect_ite_ne hf]
    have split x : (if f (flipCoord x i) ≠ f x then (1:ℝ) else 0)=
        (if d i x then 1 else 0)+(if f x= -b ∧ f (flipCoord x i)≠f x then 1 else 0) := by
      dsimp only [d]; rcases signs x with h|h <;> simp [h,nz,nz.symm]
    simp_rw [split,expect_add_distrib]; have h := trans i (fun _ => 1); linarith only [h]
  refine ⟨trans,half,?_⟩; simp_rw [←sum_boole,expect_sum_comm,half,←sum_div]; rfl

end BooleanCube
