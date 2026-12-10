/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Convexity

private def joinBits {n : ℕ} (J : Finset (Fin n)) (x z : BoolCube n) : BoolCube n :=
  fun i => if i ∈ J then x i else z i

private lemma mix {n : ℕ} (J : Finset (Fin n)) (g : BoolCube n → ℝ) :
    (𝔼 z : BoolCube n, 𝔼 x : BoolCube n, g (joinBits J x z)) = 𝔼 x, g x := by
  let e : BoolCube n × BoolCube n ≃ BoolCube n × BoolCube n :=
    { toFun := fun p => (joinBits J p.2 p.1, joinBits J p.1 p.2)
      invFun := fun p => (joinBits J p.2 p.1, joinBits J p.1 p.2)
      left_inv := fun p => by ext i <;> by_cases h : i ∈ J <;> simp [joinBits,h]
      right_inv := fun p => by ext i <;> by_cases h : i ∈ J <;> simp [joinBits,h] }
  have eq := Fintype.expect_equiv e (fun p => g (joinBits J p.2 p.1)) (fun p => g p.1)
    (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using eq

open scoped Classical in
/-- **Influence under random restrictions.** Independently of a free-coordinate set, choose
uniform values for all fixed coordinates. If each coordinate stays free with probability
$\delta$, the expected influence of each coordinate of the restricted function is $\delta$
times its original influence. The same identity holds for total influence.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.3, Corollary 4.18, p. 99.
The source samples the free coordinates independently; the identities here only
require the stated one-coordinate probabilities. -/
theorem random_restriction_influence {n : ℕ} (f : BoolCube n → ℝ)
    (μ : StdSimplex ℝ (Finset (Fin n))) (δ : ℝ)
    (marginal : ∀ i, (∑ J : Finset (Fin n), if i ∈ J then μ.weights J else 0) = δ) :
    let r := fun (J : Finset (Fin n)) (z x : BoolCube n) => f (fun i => if i ∈ J then x i else z i)
    (∀ i, (∑ J, μ.weights J * 𝔼 z, boolInfluence (r J z) i) = δ * boolInfluence f i) ∧
      (∑ J, μ.weights J * 𝔼 z, boolTotalInfluence (r J z)) = δ * boolTotalInfluence f := by
  classical
  intro r
  have each (J : Finset (Fin n)) (i : Fin n) :
      (𝔼 z, boolInfluence (r J z) i) = if i ∈ J then boolInfluence f i else 0 := by
    change (𝔼 z : BoolCube n, 𝔼 x : BoolCube n,
      ((f (joinBits J x z) - f (joinBits J (flipCoord x i) z)) / 2)^2) = _
    by_cases h : i ∈ J
    · simp only [h,ite_true]
      have flip (x z : BoolCube n) :
          joinBits J (flipCoord x i) z = flipCoord (joinBits J x z) i := by
        funext j; by_cases e : j = i <;> by_cases b : j ∈ J <;> simp_all [joinBits,flipCoord]
      simp_rw [flip]
      exact mix J (fun x => ((f x - f (flipCoord x i)) / 2)^2)
    · have flip (x z : BoolCube n) : joinBits J (flipCoord x i) z = joinBits J x z := by
        funext j; by_cases e : j = i <;> by_cases b : j ∈ J <;> simp_all [joinBits,flipCoord]
      simp [flip,h]
  have one (i : Fin n) : (∑ J, μ.weights J * 𝔼 z, boolInfluence (r J z) i) =
      δ * boolInfluence f i := by
    simp_rw [each]; rw [← marginal i, sum_mul]; apply sum_congr rfl
    intro J _; by_cases h : i ∈ J <;> simp [h]
  refine ⟨one, ?_⟩
  simp only [boolTotalInfluence,expect_sum_comm,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun i _ => one i

end BooleanCube
