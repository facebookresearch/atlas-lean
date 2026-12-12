/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryBlackwellParallelogram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open InformationTheory Set

-- Symmetric source parameters 1/4 and 3/4 cannot produce the sharper 1/8 and 7/8.
-- The same source can produce 3/8 and 5/8, with a unique noisy postprocessing.
example : let K := fun q₀ q₁ u v : ℝ => u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
    (1-1/4)*u+(1/4)*v=q₀ ∧ (1-3/4)*u+(3/4)*v=q₁
    (¬ ∃ u v,K (1/8) (7/8) u v) ∧ (∀ u v, K (3/8) (5/8) u v ↔ u=1/4 ∧ v=3/4) := by
  intro K
  have h₁ := (binary_blackwell_parallelogram (p₀ := 1/4) (p₁ := 3/4)
    (q₀ := 1/8) (q₁ := 7/8) (by norm_num)).2.1
  have h₂ := (binary_blackwell_parallelogram (p₀ := 1/4) (p₁ := 3/4)
    (q₀ := 3/8) (q₁ := 5/8) (by norm_num)).2.2
  constructor
  · intro h;have bad := h₁.mp h;norm_num [Set.mem_Icc] at bad
  · intro u v
    have h := h₂ u v
    norm_num [K,Set.mem_Icc] at h ⊢
    exact h
