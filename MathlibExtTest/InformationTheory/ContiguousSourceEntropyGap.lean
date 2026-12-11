/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ContiguousSourceEntropyGap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open scoped BigOperators ENNReal
open InformationTheory

example :
    ∃ P Q : (n : ℕ) → PMF (Fin (n+1) → Option Bool),
      (∀ n (E : Finset (Fin (n+1) → Option Bool)),
        (∑ x ∈ E, (P n x).toReal) ≤ (101/100 : ℝ) * ∑ x ∈ E, (Q n x).toReal ∧
        (∑ x ∈ E, (Q n x).toReal) ≤ (101/100 : ℝ) * ∑ x ∈ E, (P n x).toReal) ∧
      ∀ n, (shannonEntropy (Q n) - shannonEntropy (P n)) /
        ((n+1 : ℕ) : ℝ) = 1/201 := by
  obtain ⟨P, Q, he, _, hgap⟩ :=
    contiguous_source_entropy_gap (101/100 : ℝ) (by norm_num)
  refine ⟨P, Q, he, ?_⟩
  intro n
  rw [hgap]
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn]; ring
