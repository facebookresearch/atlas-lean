/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.InnovationWhiteness

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.InnovationWhitenessWanted
open scoped MatrixOrder Matrix.Norms.L2Operator

-- Two scalar observations at times 7 and 8 give the explicit two-degree upper-tail threshold.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (hv : ∀ t, Measurable (v t))
    (hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) μ)
    (hind : iIndepFun v μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    μ {ω | -2 * Real.log α < ‖v 7 ω‖ ^ 2 + ‖v 8 ω‖ ^ 2} = ENNReal.ofReal α := by
  have hzero : HasLaw (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin 1)))
      (multivariateGaussian 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)) μ := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp [multivariateGaussian, Measure.map_const]
  have h := innovationWhiteness μ (n := 1) (K := 1) (by decide) 7 8 (by decide) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) 1 Matrix.PosDef.one v hv hnoise hind
    (fun _ => 0) measurable_const 0 Matrix.PosSemidef.zero hzero (indepFun_const_left _ _)
  have ht := h.2.2.2 α hα
  change μ {ω | chiSquareCriticalValue 2 α < ∑ i : Fin 2, _} = _ at ht
  simpa [Fin.sum_univ_two, chiSquareCriticalValue_two hα, MetaMathlibExt.toEuclideanLin_one_apply]
    using ht
