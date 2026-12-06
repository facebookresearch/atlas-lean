/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.HazardTimeChange

/-!
# Tests for waiting times with a time-varying rate

A constant rate recovers the exponential distribution function; a zero rate gives a waiting
time that is infinite almost surely, and a positive constant rate one that is finite almost
surely; a nonpositive clock value gives the starting time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.HazardTimeChange

/-- With a constant rate `r ≥ 0` from time `0`, `P(T ≤ s) = 1 - exp (-r s)`: the exponential
distribution function. -/
example {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    expMeasure 1 {e | hazardTime (fun _ => r) 0 e ≤ ENNReal.ofReal s} =
      ENNReal.ofReal (1 - Real.exp (-(s * r))) := by
  rw [expMeasure_hazardTime_le (fun _ => hr) (locallyIntegrable_const r) 0 hs, ite_eq_left hs]
  simp

/-- With rate `0`, the event never happens: the waiting time is `⊤` almost surely. -/
example (τ : ℝ) : expMeasure 1 {e | hazardTime (fun _ => (0 : ℝ)) τ e = ⊤} = 1 := by
  rw [expMeasure_hazardTime_eq_top (fun _ => le_rfl) (locallyIntegrable_const 0) τ]
  simp

/-- With a constant rate `r > 0`, the total rate is infinite and the waiting time is finite
almost surely. -/
example {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    expMeasure 1 {e | hazardTime (fun _ => r) τ e = ⊤} = 0 := by
  rw [expMeasure_hazardTime_eq_top (fun _ => hr.le) (locallyIntegrable_const r) τ]
  have : ∫⁻ _ in Ioi τ, ENNReal.ofReal r = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne']
  rw [this]
  rfl

/-- A clock value `e ≤ 0` gives the starting time `τ ≥ 0` itself. -/
example {h : ℝ → ℝ} (hh : ∀ u, 0 ≤ h u) (hi : LocallyIntegrable h volume) {τ e : ℝ}
    (hτ : 0 ≤ τ) (he : e ≤ 0) : hazardTime h τ e = ENNReal.ofReal τ :=
  le_antisymm ((hazardTime_le_ofReal_iff hh hi hτ).2 ⟨le_rfl, by simpa using he⟩)
    ofReal_le_hazardTime

end MathlibExtTest.Probability.Distributions.HazardTimeChange
