/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multiaccurate predictors

A predictor is multiaccurate with respect to a collection of auditors when no auditor detects a
correlation between its own values and the predictor's residuals: for every auditor $c$, the
expected product of $c$ and the residual, label minus prediction, is at most $\alpha$ in
absolute value.

## Main definitions

* `Cslib.MachineLearning.multiaccuracyPredicate D`: the multiaccuracy predicate under the law `D`
  on individuals and binary labels, together with its characterization by the expected residuals.

## References

* M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for Fairness in
  Classification*, AIES (2019), arXiv:1805.12317v2, Section 2.1.
* U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration: Calibration
  for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513v2, Definitions 2.1
  and 2.7.
-/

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
Here $X$ is a measurable space of individuals and $D$ is a probability law on
$X \times \mathrm{Bool}$, pairs of an individual and its label. That $D$ is a probability law,
the bounds on the values of $p$ and of the auditors and the integrability of the residuals are
part of the setting; the characterization holds without them, with the integral of a
non-integrable residual taken to be $0$.

Source: introduced here, for the multiaccuracy of M. P. Kim, A. Ghorbani and J. Zou,
"Multiaccuracy: Black-Box Post-Processing for Fairness in Classification", AIES (2019),
arXiv:1805.12317v2 (the version read), Section 2.1, p. 4, which is stated there one-sided: a
hypothesis $f : X \to [0,1]$ is $(C, \alpha)$-multiaccurate when
$\mathbb{E}_{x \sim D}[c(x)(f(x) - y(x))] \le \alpha$ for every $c \in C$, where the label
$y(x)$ is a function of the individual $x$ and $\alpha \ge 0$. They adapt it from
U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, "Multicalibration: Calibration for
the (Computationally-Identifiable) Masses", ICML (2018), arXiv:1711.08513v2 (the version read),
Definitions 2.1 and 2.7, pp. 14 and 17, which bound by $\alpha$, for every set of a collection,
the absolute value of the average over that set of the prediction minus the true probability. -/
@[expose] public def multiaccuracyPredicate {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [_hD : IsProbabilityMeasure D] :
    {Multiaccurate : (X → ℝ) → Set (X → ℝ) → ℝ → Prop //
      ∀ (p : X → ℝ) (C : Set (X → ℝ)) (α : ℝ)
        (_hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
        (_hC : ∀ c ∈ C, ∀ x, c x ∈ Set.Icc (-1 : ℝ) 1)
        (_hInt : ∀ c ∈ C,
          Integrable (fun z : X × Bool ↦ c z.1 * ((z.2.toNat : ℝ) - p z.1)) D),
        Multiaccurate p C α ↔
          ∀ c ∈ C, |∫ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D| ≤ α} :=
  ⟨fun p C α ↦ ∀ c ∈ C, |∫ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D| ≤ α,
    fun _ _ _ _ _ _ ↦ Iff.rfl⟩

end Cslib.MachineLearning
