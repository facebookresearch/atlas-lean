/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Distribution.PositiveDistributionBound
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

open TopologicalSpace Metric
open scoped Distributions ComplexOrder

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

/-- The complex Dirac evaluation at `0` on complex test functions on `ℝ`. -/
private noncomputable def cdelta : 𝓓((⊤ : Opens ℝ), ℂ) →L[ℂ] ℂ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const _

-- A test function on which the complex Dirac distribution takes the value `i`, so the complex
-- statement is genuinely needed.
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted in
example : ∃ f : 𝓓((⊤ : Opens ℝ), ℂ), cdelta f = Complex.I ∧ ∃ c : ℝ, 0 ≤ c ∧
    ‖cdelta f‖ ≤ c * sSup ((fun x ↦ ‖f x‖) '' tsupport f) := by
  obtain ⟨φ, _, _, hφ⟩ := testFunction_partitionOfUnity (K := ({0} : Set ℝ))
    (ι := Unit) isCompact_singleton (U := fun _ ↦ ⊤) (by simp)
  have h0 : φ () 0 = 1 := by simpa using hφ 0 (by simp)
  let f : 𝓓((⊤ : Opens ℝ), ℂ) := Complex.I • TestFunction.postcompCLM Complex.ofRealCLM (φ ())
  have hh : cdelta f = Complex.I := by
    change Complex.I * ((φ () 0 : ℝ) : ℂ) = Complex.I
    simp [h0]
  obtain ⟨c, hc, h⟩ := PositiveDistributionBound.exists_norm_le_mul_sSup cdelta
    (fun _ hg ↦ hg 0) f.hasCompactSupport
  exact ⟨f, hh, c, hc, h f Set.Subset.rfl⟩

-- The compact set may be empty: a positive complex distribution vanishes on the test functions
-- supported in it.
example {T : 𝓓((⊤ : Opens ℝ), ℂ) →L[ℂ] ℂ} (hT : ∀ f : 𝓓((⊤ : Opens ℝ), ℂ), (∀ x, 0 ≤ f x) → 0 ≤ T f)
    {f : 𝓓((⊤ : Opens ℝ), ℂ)} (hf : tsupport f ⊆ ∅) : T f = 0 := by
  obtain ⟨c, _, h⟩ := PositiveDistributionBound.exists_norm_le_mul_sSup T hT (K := ∅)
    isCompact_empty
  simpa using h f hf
