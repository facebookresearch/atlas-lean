/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IdiosyncraticSignalProcess

/-!
# Tests for idiosyncratic signal processes

In the setting of an idiosyncratic signal process, the conditional profile distributions and the
conditional Fubini extensions are probability measures, and the process of the agents' own
signals has negligible influence almost everywhere.

Source: Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
Sections 2 and 3.1.
-/

namespace DomainsTest.Economics.IdiosyncraticSignalProcess

open MeasureTheory ProbabilityTheory Domains.Economics.IdiosyncraticSignalProcess

variable {I : Type*} [MeasurableSpace I] {S : Type*} [MeasurableSpace S] [Fintype S]
  [DiscreteMeasurableSpace S] {T₀ : Type*} [Fintype T₀] {T : Type*} [MeasurableSpace T]

/-- In the setting, every conditional profile distribution is a probability measure. -/
example {lam : Measure I} {sig : T → I → T₀} {P : Measure (S × T)} {mW : MeasurableSpace (I × T)}
    {Q : S → Measure[mW] (I × T)} (h : IsSignalSetting lam sig P mW Q) (s : S) :
    IsProbabilityMeasure (stateProfileLaw P s) := by
  have := h.isProbabilityMeasure_P
  exact isProbabilityMeasure_stateProfileLaw (h.state_pos s)

/-- In the setting, every conditional Fubini extension is a probability measure. -/
example {lam : Measure I} {sig : T → I → T₀} {P : Measure (S × T)} {mW : MeasurableSpace (I × T)}
    {Q : S → Measure[mW] (I × T)} (h : IsSignalSetting lam sig P mW Q) (s : S) :
    IsProbabilityMeasure (Q s) := by
  have := h.isProbabilityMeasure_lam
  have := h.isProbabilityMeasure_P
  have := isProbabilityMeasure_stateProfileLaw (h.state_pos s)
  exact (h.isFubiniExtension s).isProbabilityMeasure

/-- The process of the agents' own signals satisfies the negligible-influence condition for
almost every agent. -/
example [MeasurableSingletonClass I] {lam : Measure I} [IsProbabilityMeasure lam]
    (hlam : IsAtomless lam) (sig : T → I → T₀) :
    ∀ᵐ i ∂lam, ∃ A : Set I, MeasurableSet A ∧ lam A = 1 ∧
      ∀ j ∈ A, ∀ t t' : T, (∀ k, k ≠ i → sig t k = sig t' k) → sig t j = sig t' j :=
  Filter.Eventually.of_forall (negligibleInfluence_signal hlam sig)

end DomainsTest.Economics.IdiosyncraticSignalProcess
