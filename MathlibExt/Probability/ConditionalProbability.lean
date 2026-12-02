/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability

/-!
# The law of total probability for a countable partition

Mathlib states the law of total probability for two events,
`ProbabilityTheory.cond_add_cond_compl_eq`, and for the fibres of a random variable with finitely
many values, `ProbabilityTheory.sum_meas_smul_cond_fiber`. This file states it for a countable
family of pairwise disjoint events that covers almost every outcome:
`μ(s) = ∑ i, μ(s | tᵢ) μ(tᵢ)`.

## Main results

* `ProbabilityTheory.measure_eq_tsum_cond_mul`: the law of total probability for a countable
  partition, up to a null set.

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités I, "Formule des probabilités totales",
  and chapter Probabilités III, "Formule de balayage conditionnel" (discrete case),
  <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are licensed
  under CC BY-NC-SA 4.0.

`measure_eq_tsum_cond_mul` generalizes `CDIS.measure_preimage_eq_tsum_cond`, the case of the fibres
of a real random variable with countably many values, in the archived
`Atlas/CDISProbability/Code/ChapterIII/ConditionalLaws.lean` at revision `58bec24aac8a` (see
`docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Law of total probability for a countable partition.** Let $\mu$ be a finite measure on
$\Omega$ and let $(t_i)_{i \in \iota}$ be a countable family of pairwise disjoint measurable sets
whose union contains $\mu$-almost every point. Then for every measurable set $s$,
$\mu(s) = \sum_{i} \mu(s \mid t_i) \, \mu(t_i)$, where $\mu(\cdot \mid t_i)$ is the conditional
measure `μ[|t i]`. A term with $\mu(t_i) = 0$ is zero, whatever value the conditional measure
takes. -/
theorem measure_eq_tsum_cond_mul [IsFiniteMeasure μ] {ι : Type*} [Countable ι]
    {t : ι → Set Ω} (ht : ∀ i, MeasurableSet (t i)) (hdisj : Pairwise (Function.onFun Disjoint t))
    (hcover : ∀ᵐ ω ∂μ, ω ∈ ⋃ i, t i) {s : Set Ω} (hs : MeasurableSet s) :
    μ s = ∑' i, μ[s | t i] * μ (t i) := by
  have hnull : μ (⋃ i, t i)ᶜ = 0 := ae_iff.1 hcover
  simp_rw [cond_mul_eq_inter (ht _) s μ]
  rw [← measure_iUnion (fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left)
    fun i ↦ (ht i).inter hs, ← iUnion_inter, inter_comm, measure_inter_conull hnull]

end ProbabilityTheory
