/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sequences

/-! # Attainment for functions diverging at the boundary of a bounded set -/

@[expose] public section

open Set Filter
open scoped Topology

/-- A real continuous function on a nonempty bounded subset `s` of a proper metric space
attains a minimum on `s` if it tends to `+∞` along each sequence in `s` converging to a
point of `closure s` outside `s`. No closedness of `s` is assumed, and nothing is required
at boundary points that belong to `s`.
Sources: the extreme value theorem; derived here by applying it to a closed sublevel set,
as in the boundary criterion for Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412. -/
theorem Bornology.IsBounded.exists_isMinOn_of_boundary_blowup {E : Type*} [MetricSpace E]
    [ProperSpace E] {s : Set E} {g : E → ℝ} (hb : Bornology.IsBounded s) (hne : s.Nonempty)
    (hc : ContinuousOn g s) (hlim : ∀ z ∈ closure s \ s, ∀ u : ℕ → E, (∀ n, u n ∈ s) →
      Tendsto u atTop (𝓝 z) → Tendsto (g ∘ u) atTop atTop) : ∃ x ∈ s, IsMinOn g s x := by
  obtain ⟨x₀, hx₀⟩ := hne
  let t := {x ∈ s | g x ≤ g x₀}
  have hts : t ⊆ s := fun _ hx => hx.1
  have hclosed : IsClosed t := by
    apply IsSeqClosed.isClosed
    intro u z hu hz
    have hus : ∀ n, u n ∈ s := fun n => (hu n).1
    by_cases hzs : z ∈ s
    · have hgz := (hc z hzs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, .of_forall hus⟩)
      exact ⟨hzs, le_of_tendsto hgz (.of_forall fun n => (hu n).2)⟩
    · have hzcl := mem_closure_iff_seq_limit.mpr ⟨u, hus, hz⟩
      obtain ⟨n, hn⟩ := ((hlim z ⟨hzcl, hzs⟩ u hus hz).eventually_gt_atTop (g x₀)).exists
      exact False.elim ((not_lt_of_ge (hu n).2) hn)
  have hcompact := Metric.isCompact_of_isClosed_isBounded hclosed (hb.subset hts)
  obtain ⟨x, hx, hm⟩ := hcompact.exists_isMinOn ⟨x₀, hx₀, le_rfl⟩ (hc.mono hts)
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases h : g y ≤ g x₀
  · exact hm ⟨hy, h⟩
  · exact hx.2.trans (le_of_not_ge h)
