/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.WeakLpConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for weak `L²` and weak-* `L∞` integral pairings -/

namespace MathlibExtTest.MeasureTheory.Function.WeakLpConvergence

open _root_.MeasureTheory Filter
open scoped ENNReal Topology
open MathlibExt.MeasureTheory (WeakL2Convergence WeakStarLInfConvergence)

private noncomputable def sampleLaw : Measure ℝ := Measure.dirac 0

local instance : IsProbabilityMeasure sampleLaw := by
  unfold sampleLaw
  infer_instance

private theorem weakStarThree :
    WeakStarLInfConvergence sampleLaw (fun _ _ ↦ 3) (fun _ ↦ 3) :=
  ⟨fun _ ↦ memLp_const _, memLp_const _, fun _ _ ↦ tendsto_const_nhds⟩

private theorem strictOddIndices : StrictMono (fun n : ℕ ↦ 2 * n + 1) := by
  intro i j hij
  change 2 * i + 1 < 2 * j + 1
  omega

/-- Weak-* convergence of a nonzero sequence is preserved on the odd subsequence. -/
theorem weakStar_oddSubsequence :
    WeakStarLInfConvergence sampleLaw (fun _ _ ↦ 3) (fun _ ↦ 3) :=
  weakStarThree.subsequence strictOddIndices

private noncomputable def probe (n : ℕ) (_ : ℝ) : ℝ := 2 + ((n : ℝ) + 1)⁻¹

/-- With the nonconstant sequence of `L¹` tests `2 + 1/(n+1)`, averaging against a weak-*
sequence equal to `3` yields the nonzero limit `6`. -/
theorem varyingProbe_pairing : probe 0 0 ≠ probe 1 0 ∧
    Tendsto (fun n ↦ ∫ x, (3 : ℝ) * probe n x ∂sampleLaw) atTop (𝓝 6) := by
  constructor
  · norm_num [probe]
  have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hs : StrictMono (fun n : ℕ ↦ n + 1) := fun _ _ h ↦ Nat.add_lt_add_right h 1
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).comp hs.tendsto_atTop
  have he (n : ℕ) : (∫ x, ‖probe n x - 2‖ ∂sampleLaw) = ((n : ℝ) + 1)⁻¹ := by
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [sampleLaw, integral_dirac]
    simp [probe, Real.norm_eq_abs, abs_of_nonneg hn]
  have htest : Tendsto (fun n ↦ ∫ x, ‖probe n x - 2‖ ∂sampleLaw) atTop (𝓝 0) := by
    simp_rw [he]
    exact hnat
  have hbound (n : ℕ) : ∀ᵐ _ : ℝ ∂sampleLaw, ‖(3 : ℝ)‖ ≤ 3 :=
    ae_of_all _ fun _ ↦ by norm_num
  have hh := weakStar_oddSubsequence.pairing_of_l1Convergence (v := probe)
    (w := fun _ ↦ 2) hbound (fun n ↦ memLp_const (probe n 0)) (memLp_const _) htest
  norm_num [sampleLaw] at hh ⊢
  exact hh

/-- The same nonzero constant belongs to `L²` for a point mass, and its odd subsequence pairs
with the constant test `2` with limit `6`. -/
theorem weakL2_pointMass :
    Tendsto (fun _ : ℕ ↦ ∫ _ : ℝ, (3 : ℝ) * 2 ∂sampleLaw) atTop (𝓝 6) := by
  have hf : WeakL2Convergence sampleLaw (fun _ _ ↦ 3) (fun _ ↦ 3) :=
    WeakL2Convergence.const (memLp_const 3)
  have hp := (hf.subsequence strictOddIndices).pairing (fun _ ↦ 2) (memLp_const _)
  simpa only [sampleLaw, integral_dirac, show (3 : ℝ) * 2 = 6 by norm_num] using hp

/-- On the whole real line the nonzero constant is not in `L²`, so even a constant sequence
cannot be called weakly convergent by this predicate. -/
theorem weakL2_rejects_nonintegrable_constant :
    ¬ WeakL2Convergence (volume : Measure ℝ) (fun _ _ ↦ 3) (fun _ ↦ 3) := by
  intro h
  have hm := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp h.limit_mem
  simp at hm

end MathlibExtTest.MeasureTheory.Function.WeakLpConvergence
