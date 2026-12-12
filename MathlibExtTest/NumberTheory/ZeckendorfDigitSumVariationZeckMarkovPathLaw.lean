/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckMarkovPathLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-!
# Tests for the law of the Zeckendorf Markov chain

These tests specialize the law to the infinite product of uniform measures, derive
uniqueness of the invariant law, and exercise forced zeros and threshold transitions.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Lemma 20 (`jis-2024-24.3.2-lem-20`).
-/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckMarkovPathLaw

open MeasureTheory MetaMathlibExt

private theorem canonical_law (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    (Measure.infinitePi (fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1))).map
      zeckMarkovPath = μ := by
  let p : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure p := ⟨by simp [p, Real.volume_Icc]⟩
  exact zeckMarkovPath_law μ hX hT (Measure.infinitePi fun _ : ℕ => p)
    (fun j u => u j) (fun j => measurable_pi_apply j)
    (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id))
    (fun j => Measure.infinitePi_map_eval _ j)

example (μ η : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (hY : η zeckAdicᶜ = 0) (hS : MeasurePreserving zeckOdometer η η) : μ = η := by
  exact (canonical_law μ hX hT).symm.trans (canonical_law η hY hS)

example : zeckMarkovPath (fun _ => (0 : ℝ)) 2 = true ∧
    zeckMarkovPath (fun _ => (0 : ℝ)) 3 = false ∧
    zeckMarkovPath (fun _ => (0 : ℝ)) 4 = true := by
  have hg : 0 < Real.goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio
  have hp : (0 : ℝ) < 1 / Real.goldenRatio ^ 2 := by positivity
  simp only [zeckMarkovPath, hp, decide_true, Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, and_self]

example : zeckMarkovPath (fun _ => (1 : ℝ)) 2 = false ∧
    zeckMarkovPath (fun _ => (1 : ℝ)) 3 = false ∧
    zeckMarkovPath (fun _ => (1 : ℝ)) 4 = false := by
  have hg : 0 < Real.goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio
  have hp : 1 / Real.goldenRatio ^ 2 < 1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  simp only [zeckMarkovPath, hp.not_gt, decide_false, Bool.not_false,
    Bool.true_and, and_self]

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckMarkovPathLaw
