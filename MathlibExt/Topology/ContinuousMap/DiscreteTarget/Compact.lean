/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.DiscreteTarget.Hitting
public import MathlibExt.Topology.ContinuousMap.CompactDiscrete
import Mathlib.Tactic

/-!
# Agreement neighborhoods for compact-open colorings
-/

public noncomputable section
open Set Function Topology TopologicalSpace Filter
namespace ContinuousMap.DiscreteTarget

variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

lemma compact_agree (f : C(X, D)) {K : Set X} (hK : IsCompact K) :
    IsOpen {g : C(X, D) | EqOn g f K} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := ContinuousMap.discreteTopology_of_compact_domain (X := K) (Y := D)
  have o := (isOpen_discrete {f.restrict K}).preimage (ContinuousMap.continuous_restrict K)
  convert o using 1; ext g; change EqOn g f K ↔ g.restrict K = f.restrict K
  exact ⟨fun h => ContinuousMap.ext fun x => h x.property,fun h x hx =>
    congrArg (fun q : C(K, D) => q ⟨x,hx⟩) h⟩

/-- **Compact-open neighborhoods for discrete values are given by agreement on compact sets.**
At a continuous map to a discrete space, every compact-open neighborhood contains all maps
agreeing with it on some compact set. Conversely, each such agreement condition is an open
neighborhood. The source need not be Hausdorff or locally compact.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.6x, printed p. 135. -/
theorem compact_basis (f : C(X, D)) : (𝓝 f).HasBasis IsCompact
    (fun K : Set X => {g : C(X, D) | EqOn g f K}) := by
  constructor; intro A; constructor
  · intro h; obtain ⟨S,fin,hS,sub⟩ := ContinuousMap.mem_nhds_iff.mp h
    refine ⟨⋃ p ∈ S, p.1,fin.isCompact_biUnion (fun p hp => (hS _ _ hp).1),?_⟩
    intro g hg; apply sub; intro K V hp x hx; rw [hg (mem_iUnion₂.mpr ⟨(K,V),hp,hx⟩)]
    exact (hS K V hp).2.2 hx
  · rintro ⟨K,hK,sub⟩; exact mem_of_superset ((compact_agree f hK).mem_nhds (fun _ _ => rfl)) sub

/-- **A compact clopen-hitting set characterizes compact-open isolation.**
A continuous map is an isolated point of the compact-open mapping space precisely when some
compact subset of its source meets every nonempty clopen subset. This asks for a compact
clopen-hitting set, not for a compact dense subset or a compact source.

Source: Derived in connection with the counting problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.6x, printed p. 135. -/
theorem compact_isolated [Nontrivial D] (f : C(X, D)) :
    IsOpen ({f} : Set C(X, D)) ↔ ∃ K : Set X, IsCompact K ∧ Hits K := by
  rw [isOpen_iff_mem_nhds,Set.forall_mem_singleton, (compact_basis f).mem_iff]
  apply exists_congr; intro K
  exact and_congr_right fun _ => (hitting_iff f K).symm

end ContinuousMap.DiscreteTarget
