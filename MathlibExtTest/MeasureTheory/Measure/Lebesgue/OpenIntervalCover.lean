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

-- For one point, the infimum of all covering lengths is zero.
example (x : ℝ) : (⨅ (I : ℕ → Set ℝ) (_ : ∀ n, IsOpen (I n) ∧ (I n).OrdConnected)
    (_ : {x} ⊆ ⋃ n, I n), ∑' n, volume (I n)) = 0 := by
  rw [← Real.volume_eq_iInf_open_interval_cover]
  exact measure_singleton x

-- Recover nonadditivity as an inequality of values, without fixing its direction in advance.
example : ∃ A B : Set ℝ, Disjoint A B ∧ volume (A ∪ B) ≠ volume A + volume B := by
  obtain ⟨A, B, hd, hlt⟩ := Real.exists_disjoint_volume_union_lt_add
  exact ⟨A, B, hd, hlt.ne⟩
