/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Couplings witnessing a continuous process limit on compact time intervals -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Coupling criterion for a continuous path limit: for each `n`, a joint probability has as
marginals the original law and the proposed continuous path law. For every finite horizon and
positive tolerance the probability of exceeding the tolerance in sup distance tends to zero.
The criterion tests entire paths, not just fixed times. In the finite-dimensional application
the inputs are càdlàg and the limit law is on continuous paths.
Sources: P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Theorem 6.7 and §12;
Yu-Ting Chen, arXiv:2010.06025v3, Theorem 2.2. -/
def HasContinuousPathLimit {V : Type*} [MetricSpace V]
    (law : (n : ℕ) → ProbabilityMeasure (Ω n)) (Y : (n : ℕ) → ℝ≥0 → Ω n → V)
    (ν : ProbabilityMeasure C(ℝ≥0, V)) : Prop :=
  ∃ J : (n : ℕ) → ProbabilityMeasure (Ω n × C(ℝ≥0, V)),
    (∀ n, (J n).map Prod.fst = law n ∧ (J n).map Prod.snd = ν) ∧
    ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => (J n : Measure (Ω n × C(ℝ≥0, V)))
      {z | ∃ t ≤ T, ε < dist (Y n t z.1) (z.2 t)}) atTop (𝓝 0)

/-- If probability couplings approximate paths uniformly in probability on each finite horizon,
then the same couplings approximate their values at any fixed time in probability, with the
same marginals and for every positive tolerance.
Sources: derived from the coupling condition by inclusion of the one-time error event. -/
theorem HasContinuousPathLimit.atTime {V : Type*} [MetricSpace V]
    {law : (n : ℕ) → ProbabilityMeasure (Ω n)} {Y : (n : ℕ) → ℝ≥0 → Ω n → V}
    {ν : ProbabilityMeasure C(ℝ≥0, V)} (h : HasContinuousPathLimit law Y ν) (t : ℝ≥0) :
    ∃ J : (n : ℕ) → ProbabilityMeasure (Ω n × C(ℝ≥0, V)),
      (∀ n, (J n).map Prod.fst = law n ∧ (J n).map Prod.snd = ν) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (J n : Measure (Ω n × C(ℝ≥0, V)))
        {z | ε < dist (Y n t z.1) (z.2 t)}) atTop (𝓝 0) := by
  obtain ⟨J, hm, hlim⟩ := h
  refine ⟨J, hm, fun ε hε => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim t ε hε)
    (fun _ => zero_le _) (fun _ => measure_mono fun _ hz => ⟨t, le_rfl, hz⟩)

end ProbabilityTheory
