/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Full-likelihood confidence and prediction sets

Normalized log-likelihoods, likelihood thresholds, confidence sets, and their
prediction images. Coverage transfers by inclusion of the coverage events.
If the log-likelihood range is bounded above, the likelihood attains a maximum,
and the threshold parameter is nonnegative, the prediction set is nonempty.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly
identified mathematical models", Bulletin of Mathematical Biology (2024),
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983
(Section 1, equations (8)–(10) and Sections 2.2–2.3).
-/

@[expose] public section

namespace WantedExt.Biology.ProfileLikelihoodPredictionWanted

open MeasureTheory

/-- Normalized log-likelihood `ℓ̂(θ; y) = ℓ(θ; y) - sup ℓ(·; y)`: the log-likelihood
at `θ` minus its supremum over the parameter space, where the supremum of a set that is
not bounded above is read as `0`. -/
noncomputable def normLogLik {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (th : Psi × Om) : ℝ :=
  logLik th y - sSup (Set.range (fun th' => logLik th' y))

/-- Likelihood threshold `ℓ* = -Δ / 2` for a real `Δ`. In the source, `Δ` is the
`q`-quantile of the chi-squared distribution on the relevant degrees of freedom. -/
noncomputable def likThreshold (Delta : ℝ) : ℝ := -Delta / 2

/-- Full-likelihood confidence set `C_q(y) = {θ : ℓ̂(θ; y) ≥ ℓ*_p}`. -/
noncomputable def confSet {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) : Set (Psi × Om) :=
  {th | lstar ≤ normLogLik logLik y th}

/-- Full-likelihood prediction set `P_q(y) = f(C_q(y))`: the image of the confidence
set under the model prediction `f`. -/
noncomputable def predSet {Psi Om Y α : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) (f : (Psi × Om) → α) : Set α :=
  f '' confSet logLik y lstar

/-- **Coverage transfer for the full-likelihood prediction set.** For every
data-generating parameter `th0`, the prediction set covers the true prediction at
least as often as the confidence set covers the true parameter:
`Pr_th0(f(th0) ∈ P_q) ≥ Pr_th0(th0 ∈ C_q)`. This transfers whatever coverage `C_q`
has, with no identifiability hypothesis. The prediction set is nonempty whenever a maximum
likelihood estimate exists and `0 ≤ DeltaP`, since then the estimate lies in `C_q`.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly
identified mathematical models", Bulletin of Mathematical Biology (2024), Section 1
("coverage for predictions is at least as good as coverage for parameters"),
equations (8)–(10) and Sections 2.2–2.3,
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983. -/
public theorem coverage_transfer {Psi Om Y α : Type*} [MeasurableSpace Y]
    (Prob : Psi × Om → Measure Y)
    (hProb : ∀ th : Psi × Om, IsProbabilityMeasure (Prob th))
    (logLik : (Psi × Om) → Y → ℝ) (f : (Psi × Om) → α) (DeltaP : ℝ)
    (th0 : Psi × Om) :
    Prob th0 {y | f th0 ∈ predSet logLik y (likThreshold DeltaP) f} ≥
      Prob th0 {y | th0 ∈ confSet logLik y (likThreshold DeltaP)} ∧
    ∀ y : Y, BddAbove (Set.range (fun th => logLik th y)) → 0 ≤ DeltaP →
      (∃ thHat, ∀ th, logLik th y ≤ logLik thHat y) →
      (predSet logLik y (likThreshold DeltaP) f).Nonempty := by
  rcases hProb th0 with ⟨_⟩
  constructor
  · exact measure_mono (fun _ hy => ⟨th0, hy, rfl⟩)
  · intro y hbounded hDelta ⟨thHat, hmax⟩
    have hsup : sSup (Set.range (fun th => logLik th y)) = logLik thHat y :=
      le_antisymm
        (csSup_le ⟨logLik thHat y, Set.mem_range_self thHat⟩
          (by rintro _ ⟨th, rfl⟩; exact hmax th))
        (le_csSup hbounded (Set.mem_range_self thHat))
    refine ⟨f thHat, thHat, ?_, rfl⟩
    change -DeltaP / 2 ≤ logLik thHat y - sSup (Set.range (fun th => logLik th y))
    rw [hsup, sub_self]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hDelta) zero_le_two

end WantedExt.Biology.ProfileLikelihoodPredictionWanted
