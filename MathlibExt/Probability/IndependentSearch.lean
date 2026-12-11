/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Complex.Exponential

/-!
# Miss probabilities for independent searches

Use the finite product law on whole experiments. The event may encode hitting a target by a
deadline, and it need not have positive probability.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- For a probability measure `μ`, a measurable success event `s` and `k` independent draws,
the probability that all `k` miss is `(1 - μ.real s) ^ k`, including `k = 0`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollary 1.4 and §4.5; general finite-product identity derived here. -/
theorem independent_miss_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (k : ℕ) :
    (Measure.pi fun _ : Fin k => μ).real {x | ∀ i, x i ∉ s} = (1 - μ.real s) ^ k := by
  have h : {x : Fin k → Ω | ∀ i, x i ∉ s} = Set.univ.pi (fun _ => sᶜ) := by
    ext x
    simp [Set.mem_pi]
  rw [h, measureReal_def, Measure.pi_pi]
  simp [ENNReal.toReal_pow, ← probReal_compl_eq_one_sub hs, measureReal_def]

/-- For a probability measure `μ`, a measurable success event `s` and `k` independent draws,
the probability that no draw lies in `s` is at most `exp (-k * μ.real s)`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollary 1.4 and §4.5, in the proof of Corollary 4.2. -/
theorem independent_miss_le_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (k : ℕ) :
    (Measure.pi fun _ : Fin k => μ).real {x | ∀ i, x i ∉ s} ≤ Real.exp (-((k : ℝ) * μ.real s)) := by
  rw [independent_miss_probability μ hs, ← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · rw [← probReal_compl_eq_one_sub hs]
    exact ENNReal.toReal_nonneg
  · linarith [Real.add_one_le_exp (-μ.real s)]

end ProbabilityTheory
