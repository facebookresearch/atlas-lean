/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Moments of a restricted Fourier coefficient.** Let $f$ be a real-valued function on a finite
Boolean cube with sign coordinates. For $f$ and each restriction, take the Fourier coefficient at a
set of coordinates to be the uniform average of the function times the product of the signs at those
coordinates. Split the input coordinates into two blocks, fix a set $S$ in the first block, and draw
the second block uniformly. The mean of the restricted coefficient at $S$ is the joint coefficient
at $(S,\varnothing)$. Its second moment is the sum of the squared joint coefficients at $(S,T)$ over
all sets $T$ in the second block. The two blocks may have size zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.3, Corollary 3.22, p. 77; §3.5, equation (3.5), p. 84. -/
theorem restriction_coefficient_moments {m n : ℕ} (f : BoolCube m → BoolCube n → ℝ)
    (S : Finset (Fin m)) :
    let r := fun z => boolFourierCoeff m (fun x => f x z) S
    let a := fun T => 𝔼 x, 𝔼 z, f x z * (cubeChi m S x * cubeChi n T z)
    (𝔼 z, r z) = a ∅ ∧ (𝔼 z, r z ^ 2) = ∑ T, a T ^ 2 := by
  intro r a
  have coeff (T) : boolFourierCoeff n r T = a T := by
    simp only [boolFourierCoeff_eq_expect, r, a, expect_mul]
    rw [expect_comm]
    simp only [mul_assoc]
  exact ⟨(expect_eq_boolFourierCoeff_empty r).trans (coeff ∅), by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [coeff]⟩

end BooleanCube
