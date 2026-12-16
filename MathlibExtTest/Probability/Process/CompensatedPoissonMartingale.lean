/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.CompensatedPoissonMartingale

/-! # Arrival counts on an event observed before the forecasting interval -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration measurable_naturalFiltration)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (hr : 0 < r)
  (hm : ∀ t, Measurable (N t))

-- Selecting paths on which no arrival occurred by u does not bias the number of arrivals in (s,t].
example {u s t : ℝ≥0} (hus : u ≤ s) (hst : s ≤ t) :
    (∫ ω in {ω | N u ω = 0}, ((N t ω : ℝ) - N s ω) ∂P) =
      P.real {ω | N u ω = 0} * (r * ((t : ℝ) - s)) := by
  let X (v : ℝ≥0) (ω : Ω) : ℝ := N v ω
  let M (v : ℝ≥0) (ω : Ω) := X v ω - (r : ℝ) * v
  let A := {ω | N u ω = 0}
  have hmX (v) : Measurable (X v) := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hm v)
  have hA : MeasurableSet[naturalFiltration X hmX s] A := by
    simpa [A, X] using measurableSet_eq_fun (measurable_naturalFiltration hmX hus)
      (measurable_const (a := (0 : ℝ)))
  have hM : Martingale M (naturalFiltration X hmX) P := hN.compensated_martingale hr hm
  have hdecomp (ω) : X t ω - X s ω = (M t ω - M s ω) + r * ((t : ℝ) - s) := by dsimp [M]; ring
  change (∫ ω in A, X t ω - X s ω ∂P) = _
  simp_rw [hdecomp]
  have hi (v) : Integrable (M v) (P.restrict A) := (hM.integrable v).integrableOn
  have hid : Integrable (fun ω ↦ M t ω - M s ω) (P.restrict A) := (hi t).sub (hi s)
  rw [integral_add hid (integrable_const ((r : ℝ) * ((t : ℝ) - s))), integral_sub (hi t) (hi s),
    hM.setIntegral_eq hst hA, sub_self, zero_add, setIntegral_const, smul_eq_mul]

-- At time zero the initial count is only required to vanish almost surely, not on every path.
example (t : ℝ≥0) : (∫ ω, ((N t ω : ℝ) - (r : ℝ) * t) ∂P) = 0 := by
  have h := (hN.compensated_martingale hr hm).setIntegral_eq (i := 0) (j := t) zero_le
    (s := Set.univ) MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, mul_zero, sub_zero] at h
  rw [← h]; calc
    (∫ ω, (N 0 ω : ℝ) ∂P) = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (by
      filter_upwards [hN.ae_zero] with ω hω; simp [hω])
    _ = 0 := by simp
