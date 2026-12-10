/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior

/-! # Checks on Bernoulli Thompson allocation -/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSampling

-- Identical prior laws still give the diagonal mass zero.
example (h : History 2 0) : ∀ᵐ q ∂thompsonDraw h, q 0 ≠ q 1 := by
  filter_upwards [thompsonDraw_ae_injective h] with q hq
  exact fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (hq he)

-- One success on the first arm changes only that arm's success prediction.
example : (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
    (thompsonDraw (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)))).map (Function.eval 0)) {1} =
      ENNReal.ofReal (2 / 3) := by
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

example : (Cslib.MachineLearning.Bayesian.binomialKernel 1 ∘ₘ
    (thompsonDraw (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)))).map (Function.eval 1)) {1} =
      ENNReal.ofReal (1 / 2) := by
  rw [thompsonDraw_predictive]
  norm_num [successCount, pullCount]

-- No comparison is needed for one arm, even at a nonempty history.
example {t : ℕ} (h : History 1 t) : thompsonSampling.kernel t h {(0 : Fin 1)} = 1 := by
  rw [thompsonSampling_probability_matching]
  simpa only [show {q : Fin 1 → ℝ | ∀ j, j ≠ 0 → q j < q 0} = Set.univ by
    ext q; simp [Fin.fin_one_eq_zero]] using (measure_univ (μ := thompsonDraw h))

-- A genuinely possible one-round success updates the played arm, not the other arm.
-- Under this deterministic sampling rule the binary history has prior predictive mass one half.
example :
    let π : Policy 2 :=
      ⟨fun t ↦ Kernel.const (History 2 t) (Measure.dirac 0), fun _ ↦ inferInstance⟩
    let h : History 2 1 := Fin.snoc (default : History 2 0) (0, 1)
    let prior := Measure.pi (fun _ : Fin 2 ↦ betaMeasure 1 1)
    let L := fun q ↦ canonicalLaw (bernoulliEnvironment q) π 1 {h}
    (∫⁻ q, L q ∂prior) = ENNReal.ofReal (1 / 2) ∧
      (∫⁻ q, L q ∂prior)⁻¹ • prior.withDensity L =
        Measure.pi fun j : Fin 2 ↦ if j = 0 then betaMeasure 2 1 else betaMeasure 1 1 := by
  let π : Policy 2 := ⟨fun t ↦ Kernel.const (History 2 t) (Measure.dirac 0), fun _ ↦ inferInstance⟩
  let h : History 2 1 := Fin.snoc (default : History 2 0) (0, 1)
  let prior := Measure.pi (fun _ : Fin 2 ↦ betaMeasure 1 1)
  let L := fun q ↦ canonicalLaw (bernoulliEnvironment q) π 1 {h}
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  have hL (q : Fin 2 → ℝ) : L q = Cslib.MachineLearning.Bayesian.binomialKernel 1 (q 0) {1} := by
    change canonicalLaw (bernoulliEnvironment q) π (0 + 1)
      {Fin.snoc (default : History 2 0) (0, 1)} = _
    have hu : ({default} : Set (History 2 0)) = Set.univ :=
      Set.eq_univ_of_forall fun g ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim g default)
    rw [history_atom_snoc, hu, measure_univ, one_mul]
    simpa [π] using reward_atom q 0 1
  have hE : (∫⁻ q, L q ∂prior) = ENNReal.ofReal (1 / 2) := by
    have hm := (Cslib.MachineLearning.Bayesian.binomialKernel 1).measurable_coe
      (measurableSet_singleton (1 : ℕ))
    have he := lintegral_map (μ := prior) hm (measurable_pi_apply (0 : Fin 2))
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ betaMeasure 1 1) 0).map_eq] at he
    simp_rw [hL]
    rw [← he, ← Cslib.MachineLearning.Bayesian.comp_apply_singleton,
      Cslib.MachineLearning.Bayesian.binomialKernel_one_comp_betaMeasure zero_lt_one zero_lt_one]
    norm_num
  refine ⟨hE, ?_⟩
  have hh : h = fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : ℝ)) := by
    funext j
    have hj : j = Fin.last 0 := Subsingleton.elim _ _
    rw [hj]
    exact Fin.snoc_last ..
  have hp : (∫⁻ q, L q ∂prior) ≠ 0 := by rw [hE]; norm_num
  have H := bernoulli_history_posterior π h (by simp [hh]) hp
  refine H.trans ?_
  unfold thompsonDraw
  congr 1
  funext i
  fin_cases i <;> norm_num [hh, successCount, pullCount]

-- The conditional next arm has probability one when it is the only arm.
example (ν : StochasticBandit 1) :
    let P := canonicalLaw ν thompsonSampling 1
    ∀ᵐ h ∂canonicalLaw ν thompsonSampling 0,
      condDistrib (fun H : History 1 1 ↦ (H 0).1) (Fin.take 0 (by decide)) P h
        {(0 : Fin 1)} = 1 := by
  filter_upwards [condDistrib_thompsonSampling ν (0 : Fin 1) (0 : Fin 1)] with h hh
  have hu : (thompsonDraw h) {q | ∀ j : Fin 1, j ≠ 0 → q j < q 0} = 1 := by
    simp [Fin.fin_one_eq_zero]
  exact hh.trans hu

end CSLibExtTest.MachineLearning.Bandit.ThompsonSampling
