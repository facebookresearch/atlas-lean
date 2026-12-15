/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Immunology.AffinityPresentationLoss

/-!
# Tests for the joint affinity and presentation loss

With one example and no affinity label, an absent presentation label contributes nothing, while
an observed label to which the model gives probability zero makes the loss infinite. The
real-valued joint loss of `Domains.Biology.Immunology.HeteroscedasticAffinity` gives that label a
finite value.
-/

namespace Domains.Biology.Immunology.AffinityPresentationLoss

open Domains.Biology.Immunology.HeteroscedasticAffinity Cslib.MachineLearning.InformationTheory
open scoped ENNReal NNReal

variable {Θ X : Type*} (mean : Θ → X → ℝ) (var : Θ → X → ℝ≥0)
  (presentation : Θ → X → PMF Bool) (x : Fin 1 → X) (θ : Θ)

/-- One example with no affinity label and no presentation label: the loss is `0`. -/
example :
    jointAffinityPresentationLoss mean var presentation x (fun _ => none) (fun _ => none) θ =
      0 := by
  simp [jointAffinityPresentationLoss, affinityLoss]

/-- One example with no affinity label and an observed presentation label of probability `0`:
the loss is `⊤`. -/
example (b : Bool) (h : presentation θ (x 0) b = 0) :
    jointAffinityPresentationLoss mean var presentation x (fun _ => none) (fun _ => some b) θ =
      ⊤ := by
  have hce : crossEntropyLoss (presentation θ) (fun _ : Fin 1 => (x 0, b)) = ⊤ :=
    (crossEntropyLoss_eq_top_iff _ _ one_ne_zero).2 ⟨0, h⟩
  have hlog : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  simp [jointAffinityPresentationLoss, affinityLoss, presentationTerm, hce, ENNReal.mul_top hlog]

end Domains.Biology.Immunology.AffinityPresentationLoss
