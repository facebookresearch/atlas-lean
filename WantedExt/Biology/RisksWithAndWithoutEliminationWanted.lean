/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.StructuralCausalModels
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace WantedExt.Biology.RisksWithAndWithoutEliminationWanted

open MeasureTheory Cslib.MachineLearning.GraphicalModels

open scoped ENNReal NNReal

def firstEventBy {α : Type*} {n : ℕ} {U : Fin n → Type*}
    (M : FiniteSCM α n U) (treatment : Fin n) (assignment : Fin 2 → α)
    (eventTime : (Fin n → α) → ℝ≥0∞) (eventLabel : (Fin n → α) → ℕ)
    (t : ℝ≥0) (a : Fin 2) (j : ℕ) : Set ((k : Fin n) → U k) :=
  {u | eventTime (M.counterfactual treatment (assignment a) u) ≤ (t : ℝ≥0∞) ∧
    eventLabel (M.counterfactual treatment (assignment a) u) = j}

/-- **Risks with and without elimination of a competing event.** At a finite
follow-up time `t ≥ 0`, define `F a = Pr(Tᵃ ≤ t, Jᵃ = 1)` and
`G a = Pr(Yₜᵃ,ᵈ̄⁼⁰ = 1)`, together with the total-effect risk difference
`F 1 - F 0` and the controlled-direct-effect risk difference `G 1 - G 0`
for the specified elimination intervention.

This formulation uses a finite recursive structural causal model, with distinct
encodings of the two treatment assignments and a probability law on its noise
space; independence and finiteness of the noise types are not required. With no
loss to follow-up, the first-event readouts have labels `1` (target) and `2`
(competing) whenever the event time is finite. Time `∞` represents no event,
and its label is unrestricted. The intervention `doSet W w`, on nodes other
than treatment, prevents a competing first event by `t` for either assignment
at every noise value. Its binary target-event readout is the prerequisite's
`potentialOutcome` in that intervened model, and equals `1` exactly when the
target first event occurs by `t`. Both risk events are measurable. The subtype
records the two population risks and their respective contrasts.

Source: J. G. Young, M. J. Stensrud, E. J. Tchetgen Tchetgen and M. A. Hernán,
“A causal framework for classical statistical estimands in failure-time settings
with competing events”, Statistics in Medicine 39 (2020), 1199–1236,
§§4.1–4.2, equations (5)–(8), https://doi.org/10.1002/sim.8471. -/
public def_wanted risksWithAndWithoutElimination
    {α : Type*} {n : ℕ} {U : Fin n → Type*} [∀ k, MeasurableSpace (U k)]
    (M : FiniteSCM α n U) (μ : Measure ((k : Fin n) → U k))
    [IsProbabilityMeasure μ] (t : ℝ≥0) (treatment outcome : Fin n)
    (assignment : Fin 2 → α) (hAssignment : Function.Injective assignment)
    (eventTime : (Fin n → α) → ℝ≥0∞) (eventLabel : (Fin n → α) → ℕ)
    (hLabels : ∀ x, eventTime x ≠ ⊤ → eventLabel x = 1 ∨ eventLabel x = 2)
    (W : Finset (Fin n)) (w : Fin n → α) (hTreatment : treatment ∉ W)
    (hElimination : ∀ a,
      firstEventBy (M.doSet W w) treatment assignment eventTime eventLabel t a 2 = ∅)
    (readout : α → ℝ)
    (hBinary : ∀ a u,
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 0 ∨
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1)
    (hTarget : ∀ a u,
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1 ↔
        u ∈ firstEventBy (M.doSet W w) treatment assignment eventTime eventLabel t a 1)
    (hF : ∀ a, MeasurableSet
      (firstEventBy M treatment assignment eventTime eventLabel t a 1))
    (hG : ∀ a, MeasurableSet {u |
      (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1}) :
    {r : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ //
      (∀ a, r.1 a = μ.real
        (firstEventBy M treatment assignment eventTime eventLabel t a 1)) ∧
      (∀ a, r.2.1 a = μ.real {u |
        (M.doSet W w).potentialOutcome treatment (assignment a) outcome readout u = 1}) ∧
      r.2.2.1 = r.1 1 - r.1 0 ∧
      r.2.2.2 = r.2.1 1 - r.2.1 0}

end WantedExt.Biology.RisksWithAndWithoutEliminationWanted
