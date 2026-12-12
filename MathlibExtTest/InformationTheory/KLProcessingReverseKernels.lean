/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KLProcessingReverseKernels

open InformationTheory MeasureTheory ProbabilityTheory

-- Finite output divergence removes the tie at infinity.
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (W : Kernel ℝ Bool)
    [IsMarkovKernel W] (hf : klDiv (W ∘ₘ P) (W ∘ₘ Q) ≠ ⊤) :
    klDiv P Q = klDiv (W ∘ₘ P) (W ∘ₘ Q) ↔ posterior W P =ᵐ[W ∘ₘ P] posterior W Q := by
  simpa only [hf, false_or] using (kl_processing_reverse_kernels P Q W).2
