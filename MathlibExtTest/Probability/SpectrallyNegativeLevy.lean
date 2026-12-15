/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpectrallyNegativeLevy

/-! # Tests for `MathlibExt.Probability.SpectrallyNegativeLevy` -/

namespace MathlibExtTest.Probability.SpectrallyNegativeLevy

open MeasureTheory MathlibExt.Probability.SpectrallyNegativeLevy
open scoped NNReal

/-- With no jumps, the Laplace exponent of a triple is the quadratic `γ λ + σ² λ² / 2`. -/
example (γ σ l : ℝ) : laplaceExponentOfTriple γ σ 0 l = γ * l + σ ^ 2 / 2 * l ^ 2 := by
  simp [laplaceExponentOfTriple]

/-- For the pure drift exponent `ψ(λ) = λ`, the right inverse is `Φ(q) = q` for `q ≥ 0`. -/
example (q : ℝ) (hq : 0 ≤ q) : laplaceExponentRightInverse (fun l => l) q = q := by
  have h : {l : ℝ | 0 ≤ l ∧ l = q} = {q} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hl => hl.2, fun hl => ⟨by rw [hl]; exact hq, hl⟩⟩
  show sSup {l : ℝ | 0 ≤ l ∧ l = q} = q
  rw [h, csSup_singleton]

/-- The zero process is not spectrally negative: its paths are monotone. -/
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : F.IsComplete P) (hright : F.IsRightContinuous) :
    ¬ IsSpectrallyNegative P F hcomplete hright (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) := by
  intro h
  unfold IsSpectrallyNegative at h
  exact h.2.2.1 (Filter.Eventually.of_forall fun _ => monotone_const)

end MathlibExtTest.Probability.SpectrallyNegativeLevy
