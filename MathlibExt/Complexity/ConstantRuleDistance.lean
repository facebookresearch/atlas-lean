/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Variance detects distance from the two constant rules.**
Let a deterministic sign rule act on $n$ independent fair bits. Its distance from a
constant is the probability of disagreement, and its variance is the mean squared
centered response. The variance equals four times the product of the two distances;
if the smaller distance is $e$, the variance is between $2e$ and $4e$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.14 and Proposition 1.15, p. 27. -/
theorem constant_rule_distance {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) :
    let p := boolDist f (fun _ => 1)
    let q := boolDist f (fun _ => -1)
    boolVariance f = 4*p*q ∧ 2*min p q ≤ boolVariance f ∧ boolVariance f ≤ 4*min p q := by
  intro p q
  have pos : 0 ≤ p := expect_nonneg fun x _ => by split_ifs <;> norm_num
  have non : 0 ≤ q := expect_nonneg fun x _ => by split_ifs <;> norm_num
  have both : p+q=1 := by
    dsimp only [p,q,boolDist]; rw [← expect_add_distrib]
    convert Fintype.expect_const (ι := BoolCube n) (1:ℝ) using 1
    apply expect_congr rfl; intro x _; rcases sg x with h|h <;> norm_num [h]
  have mean : (𝔼 x,f x)=q-p := by
    dsimp only [q,p,boolDist]; rw [← expect_sub_distrib]; apply expect_congr rfl
    intro x _; rcases sg x with h|h <;> norm_num [h]
  have sq x : f x^2=1 := by rcases sg x with h|h <;> norm_num [h]
  have var : boolVariance f=4*p*q := by
    rw [boolVariance_eq_expect_sq_sub_sq]; simp_rw [sq]; rw [Fintype.expect_const,mean]
    nlinarith [congrArg (fun t : ℝ => t^2) both]
  refine ⟨var,?_⟩; rw [var]; rcases le_total p q with h|h
  · rw [min_eq_left h]; constructor <;>
      nlinarith [mul_nonneg pos (show 0≤2*q-1 by linarith),sq_nonneg p,congrArg (p*·) both]
  · rw [min_eq_right h]; constructor <;>
      nlinarith [mul_nonneg non (show 0≤2*p-1 by linarith),sq_nonneg q,congrArg (q*·) both]

end BooleanCube
