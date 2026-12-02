/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciToeplitz
import Mathlib.Tactic.NormNum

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
