/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.PulsatileSecretionConvolution

/-!
# Tests for the convolution model of pulsatile hormone secretion

* With no bursts, basal rate `1`, initial concentration `2` and one-compartment elimination of
  half-life `1`, the model's hypotheses hold, its concentration at the first sample is `2` and
  its secretion rate at every time `t ≥ 0` is `1`.
* One earlier secretion event at time `-1` leaves `E(t + 1) = E(1) E(t)` under one-compartment
  elimination.
* The two-compartment hypothesis is satisfiable, and one event at time `0` leaves `E(t)`.
-/

noncomputable section

namespace DomainsTest.Biology.Physiology.PulsatileSecretionConvolution

open MeasureTheory WantedExt.Biology.PulsatileSecretionConvolutionWanted

-- One-compartment elimination with half-life `1`.
private def E₁ (s : ℝ) : ℝ := Real.exp (-Real.log 2 * s / 1)

private theorem hE₁ :
    ∃ HL : ℝ, 0 < HL ∧ ∀ s : ℝ, 0 ≤ s → E₁ s = Real.exp (-Real.log 2 * s / HL) :=
  ⟨1, one_pos, fun _ _ => rfl⟩

private def model := convolutionModel 0 1 1 2 ![] ![] one_pos (fun k => k.elim0) one_pos E₁
  (Or.inl hE₁)

example : model.1.2 0 = 2 := model.2.2.1

example (t : ℝ) (ht : 0 ≤ t) : model.1.1 t = 1 := by
  rw [model.2.1 t ht]
  simp

-- A single earlier event at time `-1`.
example (t : ℝ) (ht : 0 ≤ t) : E₁ (t + 1) = E₁ 1 * E₁ t := by
  have h := initialTerm_exact_oneCompartment hE₁ (Measure.dirac (-1)) (by simp [ae_dirac_eq]) ht
  simpa [integral_dirac] using h

-- Two-compartment elimination with half-lives `1` and `2` and second-component fraction `1 / 2`.
private def E₂ (s : ℝ) : ℝ :=
  (1 - 1 / 2) * Real.exp (-Real.log 2 * s / 1) + 1 / 2 * Real.exp (-Real.log 2 * s / 2)

private theorem hE₂ : ∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
    ∀ s : ℝ, 0 ≤ s →
      E₂ s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
        f₂ * Real.exp (-Real.log 2 * s / HL₂) :=
  ⟨1, 2, 1 / 2, one_pos, two_pos, by norm_num, by norm_num, fun _ _ => rfl⟩

-- One instantaneous event of amount `1` at time `0`.
example (t : ℝ) (ht : 0 ≤ t) : ∫ z, E₂ (t - z) ∂(Measure.dirac 0) = E₂ t := by
  rw [initialTerm_exact_twoCompartment_eventAtZero hE₂ (Measure.dirac 0) (by simp [ae_dirac_eq])
    ht, integral_dirac]
  simp [E₂]

end DomainsTest.Biology.Physiology.PulsatileSecretionConvolution
