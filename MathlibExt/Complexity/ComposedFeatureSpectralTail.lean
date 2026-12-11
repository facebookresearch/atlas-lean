/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped BigOperators

/-- **A spectral-tail bound for a Boolean combination of noisy features.**
Let $m$ Boolean features on $n$ uniform sign bits feed an arbitrary Boolean gate, and let
$h$ be its output represented by signs. Multiply the input coordinatewise by an independent
mask drawn from a nonempty finite uniform seed. Suppose that on every frequency in a
specified family $F$ the mean mask parity is at most $a$. Then $(1-a)$ times the sum
of squared Fourier coefficients of $h$ on $F$ is at most twice the sum of the individual
features' flip probabilities. All features use the same perturbation; no independence
between their outputs or between mask coordinates is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.1, Proposition 3.3, p. 70; §5.5, application to compositions of
threshold gates, p. 131.
This is the concentration step for a composition, in mask-moment form; no algorithmic
running time or threshold noise estimate is asserted. -/
theorem composed_feature_spectral_tail {n m : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (mask : R → BoolCube n) (f : Fin m → BoolCube n → Bool) (g : (Fin m → Bool) → Bool)
    (F : Finset (Finset (Fin n))) (a : ℝ) (atten : ∀ S ∈ F, (𝔼 r, cubeChi n S (mask r)) ≤ a) :
    let h := fun x => cubeVal (g (fun i => f i x))
    let flip := fun i => 𝔼 r, 𝔼 x, if f i x ≠ f i (cubeMul x (mask r)) then (1:ℝ) else 0
    (1-a)*(∑ S ∈ F, boolFourierCoeff n h S ^ 2) ≤ 2*∑ i, flip i := by
  classical
  intro h flip
  let c := boolFourierCoeff n h
  let μ (S : Finset (Fin n)) := 𝔼 r, cubeChi n S (mask r)
  have norm : ∑ S, c S^2 = 1 := by
    rw [show (∑ S, c S^2) = 𝔼 x, h x^2 from (expect_sq_eq_sum_boolFourierCoeff_sq h).symm]
    simp [h,sq]
  have spec (y : BoolCube n) : (𝔼 x, h x*h (cubeMul x y)) = ∑ S, c S^2*cubeChi n S y := by
    rw [show (𝔼 x, h x*h (cubeMul x y)) = boolConv h h y by simp [boolConv,cubeMul_comm y],
      ← sum_boolFourierCoeff_mul_cubeChi (boolConv h h) y]; simp [boolFourierCoeff_boolConv,c,sq]
  have μle S : μ S ≤ 1 := expect_le univ_nonempty fun r _ => by
    rcases cubeChi_eq_one_or_neg_one S (mask r) with h|h <;> norm_num [h]
  have pt (x y : BoolCube n) : 1-h x*h y ≤ 2*∑ i, (if f i x ≠ f i y then (1:ℝ) else 0) := by
    by_cases eq : (fun i => f i x) = (fun i => f i y)
    · have out : h x=h y := congrArg (fun v => cubeVal (g v)) eq
      rw [out]; simp only [h,cubeVal_mul_self,sub_self]
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => by split <;> norm_num)
    · obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
      have lower := single_le_sum (s := univ) (f := fun j => if f j x ≠ f j y then (1:ℝ) else 0)
        (fun _ _ => by positivity) (mem_univ i)
      simp only [ite_eq_left ne] at lower
      have upper : 1-h x*h y ≤ 2 := by
        dsimp [h]; cases g (fun i => f i x) <;> cases g (fun i => f i y) <;> norm_num
      linarith only [lower,upper]
  have bound := expect_le_expect (s := univ) fun r _ => expect_le_expect (s := univ)
    fun x _ => pt x (cubeMul x (mask r))
  simp only [expect_sub_distrib,Fintype.expect_const,spec,expect_sum_comm, ← mul_expect] at bound
  change 1-(∑ S, c S^2*μ S) ≤ 2*∑ i, flip i at bound
  have rewriteB : (∑ S, (1-μ S)*c S^2) = 1-∑ S, c S^2*μ S := by
    simp only [sub_mul,one_mul,sum_sub_distrib,norm]; congr 1; apply sum_congr rfl; intros; ring
  apply le_trans _ (rewriteB.le.trans bound); rw [mul_sum]
  apply (sum_le_sum (s := F) (g := fun S => (1-μ S)*c S^2) ?_).trans
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ =>
      mul_nonneg (sub_nonneg.mpr (μle S)) (sq_nonneg _))
  · intro S hs; exact mul_le_mul_of_nonneg_right (sub_le_sub_left (atten S hs) 1) (sq_nonneg _)

end BooleanCube
