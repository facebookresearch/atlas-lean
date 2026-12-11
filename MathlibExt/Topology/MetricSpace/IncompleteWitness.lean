/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.LocallyFinite

/-!
# A bounded noncompact set in an incomplete metric space

A Cauchy sequence without a limit cannot visit a neighborhood of any point infinitely
often at every scale: such a point would be a cluster point and hence a limit. Its range
therefore gives a witness with a stronger property: every subset of the range is closed.
-/

public section

open Set Filter Topology Bornology

namespace Metric

/-- **Local finiteness of the terms of a Cauchy sequence without a limit.**
If a Cauchy sequence $u$ in a metric space $X$ does not converge to any point of $X$,
every point of $X$ has a neighborhood containing $u_n$ for only finitely many indices $n$.

Source: Existence of a closed bounded noncompact set is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.17, p. 286, https://www.jirka.org/ra/.
The local finiteness statement for a specified sequence is derived here. -/
theorem locallyFinite_singletons_of_cauchySeq_no_limit {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hu : CauchySeq u) (h : ¬ ∃ x, Tendsto u atTop (𝓝 x)) :
    LocallyFinite (fun n ↦ ({u n} : Set X)) := by
  intro x
  have nc : ¬ MapClusterPt x atTop u := fun hc ↦ h ⟨x, le_nhds_of_cauchy_adhp hu hc⟩
  rw [mapClusterPt_iff_frequently] at nc
  push Not at nc
  obtain ⟨s, hs, hn⟩ := nc
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  refine ⟨s, hs, (finite_lt_nat N).subset ?_⟩
  intro n hn
  have hh : u n ∈ s := by simpa only [mem_ofPred_eq, singleton_inter_nonempty] using hn
  exact lt_of_not_ge fun hn' ↦ hN n hn' hh

/-- **Closedness of every subset of a nonconvergent Cauchy range.**
Suppose $u$ is a Cauchy sequence in a metric space $X$ with no limit in $X$. Every
subset of its range is closed in $X$.

Source: Existence of a closed bounded noncompact set is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.17, p. 286, https://www.jirka.org/ra/.
The conclusion for all subsets of a given range is derived here. -/
theorem isClosed_subset_range_of_cauchySeq_no_limit {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hu : CauchySeq u) (h : ¬ ∃ x, Tendsto u atTop (𝓝 x)) {s : Set X} (hs : s ⊆ range u) :
    IsClosed s := by
  have hf := locallyFinite_singletons_of_cauchySeq_no_limit hu h
  let v (i : {n // u n ∈ s}) : Set X := {u i.1}
  have hf' : LocallyFinite v := hf.comp_injective Subtype.val_injective
  have hcl := hf'.isClosed_iUnion (fun _ ↦ isClosed_singleton)
  suffices he : s = ⋃ i, v i by rwa [he]
  ext x
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := hs hx
    exact mem_iUnion.mpr ⟨⟨n, hx⟩, rfl⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (show x = u i.1 from hi) ▸ i.2

/-- **An infinite countable noncompact witness whose subsets are all closed.**
Every incomplete metric space $X$ has a countably infinite bounded noncompact subset $E$
such that every subset of $E$ is closed in $X$.

Source: A closed bounded noncompact witness is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.4, Exercise 7.4.17, p. 286, https://www.jirka.org/ra/.
The countably infinite witness with all subsets closed is derived here. -/
theorem exists_countable_bounded_noncompact_all_subsets_closed (X : Type*) [MetricSpace X]
    (hX : ¬ CompleteSpace X) : ∃ E : Set X, E.Countable ∧ E.Infinite ∧ IsBounded E ∧
      ¬ IsCompact E ∧ ∀ s ⊆ E, IsClosed s := by
  have hh : ¬ ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) :=
    fun h ↦ hX (Metric.complete_of_cauchySeq_tendsto h)
  push Not at hh
  obtain ⟨u, hu, hbad⟩ := hh
  have hn : ¬ ∃ x, Tendsto u atTop (𝓝 x) := by simpa using hbad
  have hnc : ¬ IsCompact (range u) := by
    intro hc
    obtain ⟨v, _, hv⟩ := cauchySeq_tendsto_of_isComplete hc.isComplete (fun n ↦ mem_range_self n) hu
    exact hn ⟨v, hv⟩
  exact ⟨range u, countable_range u, fun hfin ↦ hnc hfin.isCompact, hu.isBounded_range,
    hnc, fun _ hs ↦ isClosed_subset_range_of_cauchySeq_no_limit hu hn hs⟩

/-- **A closed and bounded set that is not compact in an incomplete metric space.**
If the metric space $X$ is incomplete, there exists a subset of $X$ that is closed and
bounded but not compact.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.4,
Exercise 7.4.17, p. 286, https://www.jirka.org/ra/. -/
theorem exists_closed_bounded_not_isCompact_of_incomplete (X : Type*) [MetricSpace X]
    (hX : ¬ CompleteSpace X) : ∃ E : Set X, IsClosed E ∧ IsBounded E ∧ ¬ IsCompact E := by
  obtain ⟨E, _, _, hb, hnc, hcl⟩ := exists_countable_bounded_noncompact_all_subsets_closed X hX
  exact ⟨E, hcl E Subset.rfl, hb, hnc⟩

end Metric
