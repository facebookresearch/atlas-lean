/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.OpenIntervalCover

open Set MeasureTheory
open scoped ENNReal Function

-- Empty and unbounded open sets are included in the decomposition.
example : ∃ I : ℕ → Set ℝ, (∀ n, IsOpen (I n) ∧ (I n).OrdConnected) ∧
    Pairwise (Disjoint on I) ∧ ⋃ n, I n = ∅ := Real.exists_disjoint_open_intervals isOpen_empty

example : ∃ I : ℕ → Set ℝ, (∀ n, IsOpen (I n) ∧ (I n).OrdConnected) ∧
    Pairwise (Disjoint on I) ∧ ⋃ n, I n = univ := Real.exists_disjoint_open_intervals isOpen_univ

-- A null set need not itself be open to have open covers with arbitrarily small length.
example {A : Set ℝ} (h : A.Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ I : ℕ → Set ℝ, (∀ n, IsOpen (I n) ∧ (I n).OrdConnected) ∧ Pairwise (Disjoint on I) ∧
      A ⊆ ⋃ n, I n ∧ (∑' n, volume (I n)) < ε :=
  Real.exists_disjoint_interval_cover_lt (by rwa [h.measure_zero volume])
