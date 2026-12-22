/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CompressedRealMetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! # The unchanged topology and the two distinct ways a compressed Cauchy sequence can escape -/

open Set Filter Topology Real

namespace CompressedRealMetricTest

local notation "CSeq" => @CauchySeq ℝ ℕ compressedMetric.toUniformSpace inferInstance
local notation "T" => compressedMetric.toUniformSpace.toTopologicalSpace

-- The two-point distance is computed in the specified coordinate, not with capped distance.
example : compressedMetric.dist 2 (-3) = 17 / 12 := by norm_num [compressedMetric_dist]

-- Exercise 7.4.19(b–d): the same open sets, compact sets and limits (including the limit value).
example (s : Set ℝ) (u : ℕ → ℝ) (x : ℝ) :
    (@IsOpen ℝ T s ↔ IsOpen s) ∧ (@IsCompact ℝ T s ↔ IsCompact s) ∧
    (Tendsto u atTop (@nhds ℝ T x) ↔ Tendsto u atTop (𝓝 x)) := ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

-- Finite convergence and escape to negative infinity also give compressed Cauchy sequences.
example : CSeq (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧ CSeq (fun n : ℕ ↦ -(n : ℝ)) := by
  refine ⟨(cauchySeq_compressedMetric_iff _).2 (.inl ⟨0, tendsto_one_div_add_atTop_nhds_zero_nat⟩),
    (cauchySeq_compressedMetric_iff _).2 (.inr (.inr ?_))⟩
  exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

-- The positive integers converge in neither usual real topology nor its identical compressed one.
example : CSeq (fun n : ℕ ↦ (n : ℝ)) ∧ ¬ ∃ x : ℝ,
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (@nhds ℝ T x) := by
  refine ⟨compressedMetric_natCast_and_not_complete.1, ?_⟩
  rintro ⟨x, hx⟩
  exact not_tendsto_atTop_of_tendsto_nhds hx tendsto_natCast_atTop_atTop

-- Alternating between the two ends is not a third kind of Cauchy escape.
private def bothEnds (n : ℕ) : ℝ := if n % 2 = 0 then n else -(n : ℝ)

example : ¬ CSeq bothEnds := by
  intro hc
  have hidx (k : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n : ℕ, n ≤ 2 * n + k) tendsto_id
  have he : Tendsto (bothEnds ∘ fun n ↦ 2 * n + 0) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (hidx 0)).congr (fun n ↦ by simp [bothEnds])
  have ho : Tendsto (bothEnds ∘ fun n ↦ 2 * n + 1) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (hidx 1))).congr
      (fun n ↦ by simp [bothEnds, Nat.add_mod])
  rcases (cauchySeq_compressedMetric_iff bothEnds).1 hc with ⟨x, h⟩ | h | h
  · exact not_tendsto_atTop_of_tendsto_nhds (h.comp (hidx 0)) he
  · exact ho.not_tendsto disjoint_atBot_atTop (h.comp (hidx 1))
  · exact he.not_tendsto disjoint_atTop_atBot (h.comp (hidx 0))

-- Exercise 7.4.19(e,f): compare Cauchy and complete using the two different uniformities.
example : (¬ CauchySeq (fun n : ℕ ↦ (n : ℝ))) ∧ CompleteSpace ℝ ∧
    ¬ @CompleteSpace ℝ compressedMetric.toUniformSpace :=
  ⟨compressedMetric_natCast_and_not_complete.2.1, inferInstance,
    compressedMetric_natCast_and_not_complete.2.2⟩

end CompressedRealMetricTest
