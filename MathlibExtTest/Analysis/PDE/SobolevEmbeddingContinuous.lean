/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.SobolevEmbeddingContinuous

/-!
# Tests for the continuous Sobolev representative

Test the endpoints `W^{d,1}` and `W^{1,∞}`, and identify the supremum in the finite supercritical
case `W^{2,2}` in dimension three.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn sobolevNorm)
open WantedExt.Analysis.SobolevEmbeddingContinuousWanted

example {d : ℕ} (hd : 1 ≤ d) {D : Set (E d)} (hD : IsBoundedLipschitzDomain D)
    (hne : D.Nonempty) {u : E d → ℝ} (hu : MemSobolevOn d 1 D u) :
    ∃! c : C(closure D, ℝ), ∀ᵐ x ∂volume.restrict D, ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x :=
  (sobolev_embedding_continuous d hd D hD hne 1 le_rfl d hd (.inl ⟨rfl, le_rfl⟩)).1 u hu

example {d : ℕ} (hd : 1 ≤ d) {D : Set (E d)} (hD : IsBoundedLipschitzDomain D)
    (hne : D.Nonempty) : ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ u, MemSobolevOn 1 ⊤ D u →
      eLpNorm u ⊤ (volume.restrict D) ≤ C * sobolevNorm 1 ⊤ D u := by
  obtain ⟨C, hC, hfin, _, hbound⟩ :=
    (sobolev_embedding_continuous d hd D hD hne ⊤ le_top 1 le_rfl (.inr ⟨by simp, by simp⟩)).2
  exact ⟨C, hC, hfin, hbound⟩

example {D : Set (E 3)} (hD : IsBoundedLipschitzDomain D) (hne : D.Nonempty)
    {u : E 3 → ℝ} (hu : MemSobolevOn 2 2 D u) :
    ∃ c : C(closure D, ℝ), eLpNorm u ⊤ (volume.restrict D) = ⨆ x : closure D, (‖c x‖₊ : ℝ≥0∞) := by
  have hr : (3 : ℝ≥0∞) / 2 < 2 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  have h := sobolev_embedding_continuous 3 (by decide) D hD hne 2 (by norm_num)
    2 (by decide) (.inr ⟨by norm_num, by simpa using hr⟩)
  obtain ⟨c, hc, _⟩ := h.1 u hu
  obtain ⟨_, _, _, hsup, _⟩ := h.2
  exact ⟨c, hsup u hu c hc⟩
