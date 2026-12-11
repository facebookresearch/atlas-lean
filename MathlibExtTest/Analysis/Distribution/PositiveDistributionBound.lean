/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Distribution.PositiveDistributionBound

open TopologicalSpace Metric
open scoped Distributions

-- The Dirac distribution at `0` on `ℝ` is positive, so on `[-1, 1]` the value `f 0` of a test
-- function supported there is controlled by a constant times `sup_{[-1,1]} |f|`.
example : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : 𝓓((⊤ : Opens ℝ), ℝ), tsupport f ⊆ closedBall 0 1 →
    |f 0| ≤ c * sSup ((fun x ↦ |f x|) '' closedBall 0 1) := by
  obtain ⟨c, hc, h⟩ := PositiveDistributionBound.exists_abs_le_mul_sSup
    (Distribution.delta (Ω := (⊤ : Opens ℝ)) (n := ⊤) 0)
    (fun f hf ↦ by rw [Distribution.delta_apply]; exact hf 0) (isCompact_closedBall 0 1)
  exact ⟨c, hc, fun f hf ↦ by simpa [Distribution.delta_apply] using h f hf⟩

-- The zero distribution is positive; for it any compact set works.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : 𝓓((⊤ : Opens E), ℝ), tsupport f ⊆ K →
      |(0 : 𝓓'((⊤ : Opens E), ℝ)) f| ≤ c * sSup ((fun x ↦ |f x|) '' K) :=
  PositiveDistributionBound.exists_abs_le_mul_sSup 0 (fun _ _ ↦ le_rfl) hK
