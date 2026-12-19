/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.Realization
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic

/-!
# Metric models for the least partial split
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

variable {S : Set O}

lemma countable_model (h : S.Countable) : MetrizableSpace (R(S)) := by
  have : Countable S := h.to_subtype
  have : SecondCountableTopology (R(S)) := inferInstance
  infer_instance

/-- **A partially split interval is metrizable exactly for a countable splitting set.**
The partially split compact interval is metrizable if and only if the set of doubled points
is countable. Equivalently, one continuous real-valued function distinguishes the two marks
at every split point.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem metric_criterion (S : Set O) :
    (MetrizableSpace (R(S)) ↔ S.Countable) ∧
    ((∃ f : C(R(S), ℝ), jumps f = S) ↔ S.Countable) := by
  refine ⟨⟨?_, countable_model⟩, by simpa using real_support_iff S S⟩
  intro h; let : MetricSpace (R(S)) := metrizableSpaceMetric (R(S))
  let f := ContinuousMap.id (R(S))
  have jf : jumps f = S := by
    apply (jumps_subset f).antisymm; intro s hs
    exact (marked_fibers S (level s)).2.mpr ⟨⟨s, hs⟩, rfl⟩
  exact jf ▸ (countable_jumps f).1

/-- **Every continuous metric observation has a least metrizable partial-split factor.**
For a continuous map from the $S$-split interval into a metric space, the split interval
retaining just its unequal-twin set is metrizable. The map factors through it uniquely.
Among all partial splits obtained by forgetting some of $S$, a factor exists exactly when
all coordinates in this least set are retained.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem least_metric_factor {M : Type*} [MetricSpace M] (f : C(R(S), M)) :
    MetrizableSpace (R(jumps f)) ∧
    (∃! g : C(R(jumps f), M), g.comp (forget (jumps_subset f)) = f) ∧
    ∀ T : Set O, ∀ h : T ⊆ S, (∃ g : C(R(T), M), g.comp (forget h) = f) ↔ jumps f ⊆ T := by
  refine ⟨countable_model (countable_jumps f).1, (least_factor f).2, ?_⟩
  intro T h; constructor
  · rintro ⟨g, eg⟩; apply (descend_iff h f).mp; refine ⟨g, eg, ?_⟩
    intro k ek; ext y; obtain ⟨p, rfl⟩ := onto h y
    exact congrArg (fun c : C(R(S), M) => c p) (ek.trans eg.symm)
  · exact fun sub => ((descend_iff h f).mpr sub).exists

end Topology.SplitInterval
