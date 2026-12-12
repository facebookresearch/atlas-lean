/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **Poisson random measure with σ-finite intensity.** The wanted predicate characterizes
measure-valued maps with measurable evaluations, samples that are countable sums of finite
integer-valued measures, Poisson laws on sets of finite intensity, almost-sure infinity on
sets of infinite intensity, and jointly independent evaluations on every finite family of
disjoint measurable sets. Each sample is a countably additive measure because its type is
`Measure E`.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2017), Definition 3.1 and equation (1.4), https://doi.org/10.1017/9781316104477.
Their s-finite intensity assumption includes the σ-finite case stated here. The probability
space is explicit, and the natural-valued Poisson law is mapped into `ℝ≥0∞`. -/
def_wanted IsPoissonRandomMeasure {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P] :
    { predicate : (Ω → Measure E) → Prop //
      ∀ N : Ω → Measure E, predicate N ↔
        (∀ A : Set E, MeasurableSet A → Measurable (fun ω ↦ N ω A)) ∧
        (∀ ω : Ω, ∃ (ι : Type*) (_ : Countable ι) (ν : ι → Measure E),
          (∀ i, IsFiniteMeasure (ν i)) ∧
          (∀ (i : ι) (A : Set E), MeasurableSet A →
            ∃ n : ℕ, ν i A = (n : ℝ≥0∞)) ∧
          N ω = Measure.sum ν) ∧
        (∀ A : Set E, MeasurableSet A → μ A < ∞ →
          HasLaw (fun ω ↦ N ω A)
            ((poissonMeasure (μ A).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) P) ∧
        (∀ A : Set E, MeasurableSet A → μ A = ∞ →
          ∀ᵐ ω ∂P, N ω A = ∞) ∧
        (∀ (k : ℕ) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
          Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
          iIndepFun (fun i ω ↦ N ω (A i)) P) }

end ProbabilityTheory
