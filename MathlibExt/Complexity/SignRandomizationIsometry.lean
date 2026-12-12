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

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open BooleanCube

/-- **Independent coordinate signs preserve the quadratic norm of a product test.**
On $n$ independent symbols of a finite alphabet with a full-support probability law,
write a real response as the sum of its pairwise orthogonal components indexed by
coordinate subsets. Multiply each component by the product of the corresponding fair
independent signs. At each input the signed second moment is the sum of the squared
components; averaging over the input recovers the second moment of the original response.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Definition 10.32 and equation (10.10), p. 298; Proposition 10.34, p. 299.
The proposition gives the global quadratic norm identity for the orthogonal components; the
conditional second-moment formula at every fixed input is proved here. -/
theorem sign_randomization_isometry {A : Type*} [Fintype A] (n : ℕ)
    (law : {p : A → ℝ // (∀ a, 0 < p a) ∧ ∑ a, p a = 1})
    (u : Finset (Fin n) → (Fin n → A) → ℝ) (f : (Fin n → A) → ℝ)
    (dec : ∀ x, f x = ∑ S, u S x) :
    let w := fun x : Fin n → A => ∏ i, law.val (x i)
    (∀ S T, S ≠ T → (∑ x, w x * u S x * u T x) = 0) →
    let g := fun (r : BoolCube n) x => ∑ S, u S x * cubeChi n S r
    (∀ x, (𝔼 r, g r x ^ 2) = ∑ S, u S x ^ 2) ∧
      (∑ x, w x * (𝔼 r, g r x ^ 2)) = ∑ x, w x * f x ^ 2 := by
  classical
  intro w orth g
  have point x : (𝔼 r, g r x^2)=∑ S,u S x^2 := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq (fun r => g r x)]
    simp only [g,boolFourierCoeff_sum_mul_cubeChi]
  refine ⟨point,?_⟩; simp_rw [point,dec,pow_two,sum_mul,mul_sum]; rw [sum_comm]
  conv_rhs => rw [sum_comm]; enter [2,S]; rw [sum_comm]
  apply sum_congr rfl; intro S _
  have term T : (∑ x,w x*(u S x*u T x))=if S=T then ∑ x,w x*(u S x*u S x) else 0 := by
    by_cases e : S=T
    · simp [e]
    · rw [ite_eq_right e]; simpa only [mul_assoc] using orth S T e
  conv_rhs => enter [2,T]; rw [term T]
  simp

end MathlibExt.Complexity
