/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.BayesianRKHSRegression
import Mathlib.Tactic.NormNum

/-!
# Tests of the Bayesian RKHS regression definitions

Small marker vectors exercise the average squared distance, the Gaussian kernel at the diagonal
and at bandwidth zero, the kernel matrix, and the off-diagonal median of a one-individual sample.
-/

open Domains.Biology.StatisticalGenetics.BayesianRKHSRegression

-- Two markers: squared differences 0 and 4 average to 2.
example : markerDistance 2 ![1, 2] ![1, 4] = 2 := by
  norm_num [markerDistance, Fin.sum_univ_two]

-- A marker vector has kernel value 1 with itself, at every bandwidth.
example (p : ℕ) (h : ℝ) (a : Fin p → ℝ) : gaussianKernel p h a a = 1 := by
  simp [gaussianKernel, markerDistance]

-- At bandwidth zero the kernel is identically 1.
example (p : ℕ) (a b : Fin p → ℝ) : gaussianKernel p 0 a b = 1 := by
  simp [gaussianKernel]

-- The kernel matrix holds the kernel at the individuals' marker vectors.
example (K : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (x : Fin 2 → Fin 1 → ℝ) :
    kernelMatrix K x 0 1 = K (x 0) (x 1) := rfl

-- A single individual has no off-diagonal pair, hence no off-diagonal median.
example (A : Matrix (Fin 1) (Fin 1) ℝ) (m : ℝ) : ¬ offDiagonalMedian A m := by
  intro h
  obtain ⟨⟨ij, hij⟩, -⟩ := h
  exact (Finset.mem_filter.mp hij).2 (Subsingleton.elim _ _)
