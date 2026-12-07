/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Omnipredictors

Canonical loss post-processing and the Bayes omnipredictor guarantee.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open CSLibExt.MachineLearning.GeneralizationBounds

namespace CSLibExt.MachineLearning.Omnipredictors

/-- Expected loss of action `t` under a binary forecast `v`; `true` is label one.
Source: Gopalan et al., *Omnipredictors* (ITCS 2022), Definition 4.1. -/
noncomputable def bernoulliLoss (ℓ : ℝ → Bool → ℝ) (v : unitInterval) (t : ℝ) : ℝ :=
  ∫ y, ℓ t y ∂bernoulliMeasure true false v

/-- **Omnipredictor with a supplied post-processing.** For a supplied action map `k`, the
predictor `p` is an `ε`-omnipredictor for the losses `L` against the comparators `C` when
`ε ≥ 0` and, for every loss `ℓ ∈ L`, the losses of the selected actions `k ℓ ∘ p` and of every
comparator are integrable and the risk of `k ℓ ∘ p` is at most the extended-real infimum of the
comparator risks plus `ε`. The action map is an argument, not chosen here; no optimal
comparator, nonempty comparator class, or lower bound on comparator risks is presumed.

Sources: Gopalan et al., *Omnipredictors* (ITCS 2022), §4, Definition 3, which permits any
loss-dependent post-processing. In Gopalan et al., *Loss Minimization through the Lens of
Outcome Indistinguishability* (ITCS 2023), Definition 3.7, `k ℓ` is the Bernoulli-optimal
decision function; here that optimality is the separate hypothesis `hkOptimal` of
`bayes_isOmnipredictor`. -/
noncomputable def IsOmnipredictor {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (p : X → unitInterval)
    (L : Set (ℝ → Bool → ℝ)) (C : Set (X → ℝ))
    (k : (ℝ → Bool → ℝ) → unitInterval → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ℓ ∈ L,
    Integrable (fun z => ℓ (k ℓ (p z.1)) z.2) D ∧
    (∀ c ∈ C, Integrable (fun z => ℓ (c z.1) z.2) D) ∧
    (risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x)) : EReal) ≤
      (⨅ c : C, (risk (fun a z => ℓ (a z.1) z.2) D (c : X → ℝ) : EReal)) + (ε : EReal)

/-- **Bayes omnipredictor.** A Bayes forecast is simultaneously an omnipredictor for every
loss in `L`, with error `η` when each data-independent action map `k ℓ` is `η`-optimal under
every Bernoulli forecast. With `η = 0`, the action maps are exact minimizers and the error is
zero. The predictor is shared across the loss family; the loss can be chosen after learning.

The action infimum ranges over all real actions. An interval-restricted action is allowed
only if its loss is within `η` of this unrestricted infimum, including the restriction cost.
Neither action nor comparator infima need be attained, and minimizer ties are unrestricted.

This is the measurable, integrable formulation: the forecast, action maps, comparator
functions and loss sections are measurable, and every risk in the guarantee is integrable.
The Bayes condition is equality almost everywhere with the conditional expectation of the
zero-one label given the feature sigma-algebra. Infima are taken in `EReal` to handle empty
or unbounded-below classes without the default-value convention for real infima.

Sources: P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*,
ITCS 2022, arXiv:2109.05389, Definition 4.1 and Lemma 4.2; P. Gopalan, L. Hu, M. P. Kim,
O. Reingold and U. Wieder, *Loss Minimization through the Lens of Outcome
Indistinguishability*, ITCS 2023, arXiv:2210.08649, Definition 3.7. -/
theorem_wanted bayes_isOmnipredictor {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (p : X → unitInterval)
    (L : Set (ℝ → Bool → ℝ)) (C : Set (X → ℝ))
    (k : (ℝ → Bool → ℝ) → unitInterval → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hp : Measurable p) (hk : ∀ ℓ ∈ L, Measurable (k ℓ))
    (hc : ∀ c ∈ C, Measurable c) (hℓ : ∀ ℓ ∈ L, ∀ y, Measurable (fun t => ℓ t y))
    (hpBayes : ∀ᵐ z ∂D,
      condExp (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) D
        (fun z => if z.2 then (1 : ℝ) else 0) z = (p z.1 : ℝ))
    (hkOptimal : ∀ ℓ ∈ L, ∀ v : unitInterval,
      (bernoulliLoss ℓ v (k ℓ v) : EReal) ≤
        (⨅ t : ℝ, (bernoulliLoss ℓ v t : EReal)) + (η : EReal))
    (hkIntegrable : ∀ ℓ ∈ L, Integrable (fun z => ℓ (k ℓ (p z.1)) z.2) D)
    (hcIntegrable : ∀ ℓ ∈ L, ∀ c ∈ C, Integrable (fun z => ℓ (c z.1) z.2) D) :
    IsOmnipredictor D p L C k η

end CSLibExt.MachineLearning.Omnipredictors

end
