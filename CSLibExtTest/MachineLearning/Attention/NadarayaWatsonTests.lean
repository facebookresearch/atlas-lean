/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.NadarayaWatson
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for softmax attention as a Nadaraya–Watson kernel smoother -/

public section

namespace CSLibExtTest.MachineLearning.Attention.NadarayaWatsonTests

open Cslib.MachineLearning Cslib.MachineLearning.Attention.NadarayaWatson

-- Equal weights average the values, whatever their common positive size.
example : nadarayaWatson (fun _ : Fin 2 => (3 : ℝ)) ![![2], ![4]] = ![3] := by
  rw [nadarayaWatson_eq_centerMass]
  ext i
  fin_cases i
  norm_num [Finset.centerMass, Fin.sum_univ_two]

-- Unequal weights: weights 1 and 3 on the values 0 and 4 give 3, not the midpoint 2.
example : nadarayaWatson ![(1 : ℝ), 3] ![![0], ![4]] = ![3] := by
  rw [nadarayaWatson_eq_centerMass]
  ext i
  fin_cases i
  norm_num [Finset.centerMass, Fin.sum_univ_two]

-- With no indices, the softmax-weighted sum and the estimate are both `0`.
example (x : Fin 0 → ℝ) (v : Fin 0 → Fin 2 → ℝ) :
    ∑ j, softmax x j • v j = 0 ∧ nadarayaWatson (fun j => Real.exp (x j)) v = 0 := by
  refine ⟨by simp, ?_⟩
  rw [← sum_softmax_smul_eq_nadarayaWatson]
  simp

-- With zero total weight the estimate is `0` (Lean's `x / 0 = 0`), unlike softmax weights.
example (v : Fin 2 → Fin 1 → ℝ) : nadarayaWatson ![(1 : ℝ), -1] v = 0 := by
  rw [nadarayaWatson_eq_centerMass]
  simp [Finset.centerMass, Fin.sum_univ_two]

-- At the zero scores, softmax attention is the plain average of the values.
example (v : Fin 2 → Fin 1 → ℝ) :
    ∑ j, softmax (fun _ : Fin 2 => (0 : ℝ)) j • v j = nadarayaWatson (fun _ => 1) v := by
  simpa using sum_softmax_smul_eq_nadarayaWatson (fun _ : Fin 2 => (0 : ℝ)) v

-- The Gaussian form needs no sign condition on `β`: at `β = 0` both kernels are constant.
example {dk : ℕ} {q k : EuclideanSpace ℝ (Fin dk)} (hq : q ∈ Metric.sphere 0 1)
    (hk : k ∈ Metric.sphere 0 1) :
    gaussianKernel (2 / 0) ‖q - k‖ = exponentialKernel 0 q k := by
  simpa using gaussianKernel_norm_sub_of_mem_sphere 0 hq hk

-- Both clauses of the main theorem, applied to three keys on the unit circle.
example (β : ℝ) (hβ : 0 < β) (q : EuclideanSpace ℝ (Fin 2))
    (k : Fin 3 → EuclideanSpace ℝ (Fin 2)) (v : Fin 3 → Fin 4 → ℝ)
    (hq : q ∈ Metric.sphere 0 1) (hk : ∀ j, k j ∈ Metric.sphere 0 1) :
    nadarayaWatson (fun j => exponentialKernel β q (k j)) v
      = nadarayaWatson (fun j => gaussianKernel (2 / β) ‖q - k j‖) v := by
  obtain ⟨h₁, h₂⟩ := softmax_attention_eq_nadaraya_watson (by norm_num) (by norm_num)
    (by norm_num) β hβ q k v
  rw [← h₁, h₂ hq hk]

end CSLibExtTest.MachineLearning.Attention.NadarayaWatsonTests
