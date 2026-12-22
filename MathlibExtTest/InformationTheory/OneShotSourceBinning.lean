/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.OneShotSourceBinning

open InformationTheory

-- A source need not have finite support or be sorted by probability.
example (p : PMF ℕ) (k : ℕ) : ∃ (f : ℕ → Fin (2^k)) (g : Fin (2^k) → ℕ),
    (p.toOuterMeasure {x | g (f x) ≠ x}).toReal ≤
      (p.toOuterMeasure {x | (p x).toReal < (2:ℝ)^(1-(k:ℝ))}).toReal + (2:ℝ)^(-(1:ℝ)) := by
  obtain ⟨f,g,h⟩ := one_shot_source_compression p k
  exact ⟨f,g,h 1 (by norm_num)⟩
