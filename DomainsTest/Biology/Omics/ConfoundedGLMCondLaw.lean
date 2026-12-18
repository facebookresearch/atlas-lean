/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import DomainsTest.Biology.Omics.ConfoundedGLMSample
public import Domains.Biology.Omics.ConfoundedGLMCondLaw

/-!
# Tests for events of a confounded GLM sample through the conditional law of the responses

On the joint witness of `DomainsTest.Biology.Omics.ConfoundedGLMSample`, a fair sign with responses
from the unit-variance Gaussian family, every law of the family is a probability measure, so the
transfer bounds each event of the sample by `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability Domains.Biology.Omics.ConfoundedGLM
open DomainsTest.Biology.Omics.ConfoundedGLMSample

namespace DomainsTest.Biology.Omics.ConfoundedGLMCondLaw

/-- The transfer on the joint witness, with the bound `1` of a probability measure. -/
example (S : Set ((Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) × (Fin 1 → Fin 1 → ℝ)))
    (hS : MeasurableSet S) :
    μs.real {ω | (Xs ω, Ws ω) ∈ Set.univ ∧ ((Xs ω, Ws ω), Ys ω) ∈ S} ≤ 1 :=
  measureReal_le_of_condLaw _ μs Xs Ws Ys Bs 1 0 isConfoundedSample_s Set.univ
    MeasurableSet.univ S hS zero_le_one fun xw _ => by
      have : ∀ i j, IsProbabilityMeasure ((gaussianFamily 1 one_ne_zero).law
          (naturalParamMatrix xw.1 (Bs + 1 * 0) xw.2 1 i j)) := fun _ _ => inferInstance
      exact measureReal_le_one

end DomainsTest.Biology.Omics.ConfoundedGLMCondLaw
