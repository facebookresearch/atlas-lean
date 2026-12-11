/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciToeplitz

open MetaMathlibExt Matrix

-- The smallest admissible size and initial values give eventual positivity of Fibonacci itself.
example : ∃ N : ℕ, ∀ n ≥ N, 0 < generalizedPFibonacci 1 0 1 n := by
  obtain ⟨N, hN⟩ := generalizedHyperFibonacci_toeplitz_det_eventually_pos 1 0 1
    (by decide) (by decide) (by decide) 1 (by decide)
  refine ⟨N, fun n hn => ?_⟩
  simpa only [det_fin_one, of_apply, Fin.val_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_self,
    generalizedHyperFibonacci] using hN n hn

-- At size three the natural subtractions are already exact at n = 2,
-- but the determinant is still negative: the eventual qualifier matters.
example : (of fun i j : Fin 3 => generalizedHyperFibonacci 1 0 1 2 (2 + i - j)).det = -1 := by
  rw [det_fin_three]
  decide +kernel

-- At the same size and initial values one already obtains strict positivity at n = 12.
example : (of fun i j : Fin 3 => generalizedHyperFibonacci 1 0 1 2 (12 + i - j)).det = 44 := by
  rw [det_fin_three]
  decide +kernel

-- For every order at least two, size two is strictly below the boundary covered by Theorem 8.
-- Positivity of this determinant gives strict, not just weak, eventual log-concavity.
example (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) (hr : 2 ≤ r) :
    let W := generalizedHyperFibonacci p a b r
    ∃ N : ℕ, ∀ n ≥ N, W (n - 1) * W (n + 1) < W n ^ 2 := by
  obtain ⟨N, hN⟩ := generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le p a b hp ha hb
    r 2 (by omega) (by decide) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [det_fin_two] at h
  simpa [of_apply, sq, sub_pos] using h

-- At size three and hyper-order four, the determinant with p=1, a=0, b=1 and n=2 is 6.
example : (of fun i j : Fin 3 => generalizedHyperFibonacci 1 0 1 4 (2 + i - j)).det = 6 := by
  rw [det_fin_three]
  decide +kernel
