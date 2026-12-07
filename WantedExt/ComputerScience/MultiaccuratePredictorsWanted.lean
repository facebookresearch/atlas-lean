/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace Cslib.MachineLearning

/-- **Multiaccurate predictors.** A predictor `p : X → [0,1]` is `α`-multiaccurate
with respect to a collection `C` of auditors `c : X → [-1,1]` precisely when every
auditor has absolute expected residual at most `α` under the probability law `D`.
Binary labels are represented by `Bool`, with `false` and `true` interpreted as
the real numbers zero and one. The residuals are assumed integrable, making the
expectations well defined; bounded measurable predictors and auditors satisfy
this condition. For a subpopulation indicator, the bound is on the unnormalized
residual, weighted by the probability of that subpopulation.

Sources: Hebert-Johnson, Kim, Reingold and Rothblum, *Multicalibration: Calibration
for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513;
Kim, Ghorbani and Zou, *Multiaccuracy: Black-Box Post-Processing for Fairness in
Classification*, AIES (2019), arXiv:1805.12317. -/
public def_wanted multiaccuracyPredicate {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] :
    {Multiaccurate : (X → ℝ) → Set (X → ℝ) → ℝ → Prop //
      ∀ (p : X → ℝ) (C : Set (X → ℝ)) (α : ℝ)
        (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
        (hC : ∀ c ∈ C, ∀ x, c x ∈ Set.Icc (-1 : ℝ) 1)
        (hInt : ∀ c ∈ C,
          Integrable (fun z : X × Bool ↦ c z.1 * ((z.2.toNat : ℝ) - p z.1)) D),
        Multiaccurate p C α ↔
          ∀ c ∈ C, |∫ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D| ≤ α}

end Cslib.MachineLearning
