/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InverseTimeGaussianAllocation

open MathlibExt.Analysis.Convex.WaterFillingCertificate in
-- Allocate four units across two uses with unit noise: using only the first coordinate
-- gives the lower bound, while the upper bound holds even after optimizing both powers.
example : let V := sSup ((fun u : Fin 2 → ℝ => Real.log 2 *
      sumRateBits (fun i => (1 / ((i.val : ℝ) + 1)) ^ 2 / 1) u) '' powerFeasible 4)
    Real.log 5 / 2 ≤ V ∧ V ≤ Real.sqrt 8 / 2 := by
  intro V
  have h := InformationTheory.inverse_time_gaussian_allocation (P := 2) (v := 1)
    (by norm_num) (by norm_num)
  have lo := h.1 1
  have hi := h.2.1 2
  simp only [Nat.reduceAdd] at lo
  norm_num [V] at lo hi ⊢
  exact ⟨lo,hi⟩
