/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Module.RankLowerSemicontinuous

@[expose] public section

open scoped Topology

namespace MathlibExtTest.Analysis.Normed.Module.RankLowerSemicontinuous

-- Only the target needs to be finite-dimensional: the source is an arbitrary normed space.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpen {L : E →L[ℝ] ℝ × ℝ | Function.Surjective L} :=
  ContinuousLinearMap.isOpen_surjective

-- Continuous linear maps close to the first projection `ℝ² → ℝ` are still surjective.
example : ∀ᶠ L : ℝ × ℝ →L[ℝ] ℝ in 𝓝 (ContinuousLinearMap.fst ℝ ℝ ℝ), Function.Surjective L :=
  ContinuousLinearMap.isOpen_surjective.mem_nhds fun x ↦ ⟨(x, 0), rfl⟩

-- The first projection has rank one, computed through the surjectivity criterion.
example : Module.finrank ℝ
    (LinearMap.range (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ)) = 1 := by
  rw [← Module.finrank_self ℝ, ← ContinuousLinearMap.surjective_iff_finrank_range_eq]
  exact fun x ↦ ⟨(x, 0), rfl⟩

-- The inclusion `ℝ → ℝ²` is injective, so its rank is one.
example : Module.finrank ℝ
    (LinearMap.range (ContinuousLinearMap.inl ℝ ℝ ℝ : ℝ →ₗ[ℝ] ℝ × ℝ)) = 1 := by
  rw [← Module.finrank_self ℝ, ← ContinuousLinearMap.injective_iff_finrank_range_eq]
  exact fun x y h ↦ congrArg Prod.fst h

-- Lower semicontinuity: maps near a map of rank at least one still have rank at least one.
example (L : ℝ →L[ℝ] ℝ × ℝ)
    (hL : 0 < Module.finrank ℝ (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ × ℝ))) :
    ∀ᶠ L' : ℝ →L[ℝ] ℝ × ℝ in 𝓝 L, 0 < Module.finrank ℝ (LinearMap.range (L' : ℝ →ₗ[ℝ] ℝ × ℝ)) :=
  ContinuousLinearMap.lowerSemicontinuous_finrank_range L 0 hL

-- Edge case: the condition `0 ≤ rank` holds everywhere, so its set is the whole space.
example : IsOpen {L : ℝ →L[ℝ] ℝ | 0 ≤ Module.finrank ℝ (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ))} :=
  ContinuousLinearMap.isOpen_setOf_le_finrank_range 0

end MathlibExtTest.Analysis.Normed.Module.RankLowerSemicontinuous
