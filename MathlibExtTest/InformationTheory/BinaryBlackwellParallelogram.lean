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
    (q₀ := 1/8) (q₁ := 7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.1
  have h₂ := (binary_blackwell_parallelogram (p₀ := 1/4) (p₁ := 3/4)
    (q₀ := 3/8) (q₁ := 5/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2
  constructor
  · intro h;have bad := h₁.mp h;norm_num [Set.mem_Icc] at bad
  · intro u v
    have h := h₂ u v
    norm_num [K,Set.mem_Icc] at h ⊢
    exact h

/-- The testing region of the success probabilities `(c₀, c₁)`. -/
private def R (c₀ c₁ : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1, z = ((1-c₀)*u+c₀*v, (1-c₁)*u+c₁*v)}

private lemma incl_iff {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : p₀ ∈ Icc (0:ℝ) 1) (hp₁ : p₁ ∈ Icc (0:ℝ) 1)
    (hq₀ : q₀ ∈ Icc (0:ℝ) 1) (hq₁ : q₁ ∈ Icc (0:ℝ) 1) (hlt : p₀ < p₁) :
    R q₀ q₁ ⊆ R p₀ p₁ ↔ (p₁*q₀-p₀*q₁ ∈ Icc 0 (p₁-p₀) ∧
      (1-p₀)*q₁-(1-p₁)*q₀ ∈ Icc 0 (p₁-p₀)) :=
  (binary_blackwell_parallelogram hp₀ hp₁ hq₀ hq₁ hlt).1.trans
    (binary_blackwell_parallelogram hp₀ hp₁ hq₀ hq₁ hlt).2.1

-- Identity: every experiment's region contains itself, through the kernel `(0, 1)`.
example : R (1/4) (3/4) ⊆ R (1/4) (3/4) ∧ ∀ u v : ℝ, (u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
    (1-1/4)*u+(1/4)*v = 1/4 ∧ (1-3/4)*u+(3/4)*v = 3/4) ↔ u = 0 ∧ v = 1 := by
  have h := binary_blackwell_parallelogram (p₀ := 1/4) (p₁ := 3/4) (q₀ := 1/4) (q₁ := 3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(incl_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num), fun u v => ?_⟩
  have k := h.2.2 u v
  norm_num [Set.mem_Icc] at k ⊢
  exact k

-- Bit flip: the region of `(3/4, 1/4)` is contained in that of `(1/4, 3/4)`, through the
-- kernel `(1, 0)`.
example : R (3/4) (1/4) ⊆ R (1/4) (3/4) ∧ ∀ u v : ℝ, (u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
    (1-1/4)*u+(1/4)*v = 3/4 ∧ (1-3/4)*u+(3/4)*v = 1/4) ↔ u = 1 ∧ v = 0 := by
  have h := binary_blackwell_parallelogram (p₀ := 1/4) (p₁ := 3/4) (q₀ := 3/4) (q₁ := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(incl_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num), fun u v => ?_⟩
  have k := h.2.2 u v
  norm_num [Set.mem_Icc] at k ⊢
  exact k

-- A deterministic source `(0, 1)` produces the constant target `(1/3, 1/3)`.
example : R (1/3) (1/3) ⊆ R 0 1 :=
  (incl_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)

-- One bound fails at a time: from `(1/4, 3/4)`, the target `(0, 1/2)` has a negative first
-- determinant and the target `(1/2, 1)` has a second determinant above `1/2`.
example : ¬ R 0 (1/2) ⊆ R (1/4) (3/4) ∧ ¬ R (1/2) 1 ⊆ R (1/4) (3/4) := by
  constructor
  · intro h
    have k := (incl_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mp h
    norm_num [Set.mem_Icc] at k
  · intro h
    have k := (incl_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mp h
    norm_num [Set.mem_Icc] at k
