/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Incidence
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Upper and lower observations of the subgroup lattice operations
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

abbrev meet (p : C × C) : C := pack (carrier p.1 ⊓ carrier p.2) (p.1.property.inter p.2.property)
abbrev join (p : C × C) : C := pack (carrier p.1 ⊔ carrier p.2).topologicalClosure isClosed_closure

lemma meet_miss (K : Set ℝ) (c : IsCompact K) : IsOpen (meet ⁻¹' misses K) := by
  apply miss_open_of_graph _ K c
  have left : IsClosed {p : (C × C) × ℝ | p.2 ∈ carrier p.1.1} :=
    incident_closed.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have right : IsClosed {p : (C × C) × ℝ | p.2 ∈ carrier p.1.2} :=
    incident_closed.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact left.inter right

lemma join_hit (U : Set ℝ) (op : IsOpen U) : IsOpen (join ⁻¹' hits U) := by
  apply isOpen_iff_mem_nhds.mpr; rintro ⟨H, K⟩ ⟨x, cl, hx⟩
  obtain ⟨y, hy, mem⟩ := mem_closure_iff_nhds.mp cl U (op.mem_nhds hx)
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp mem
  obtain ⟨V, W, oV, oW, av, bw, sub⟩ := isOpen_prod_iff.mp (op.preimage continuous_add) a b hy
  refine mem_of_superset (prod_mem_nhds ((open_hits oV).mem_nhds ⟨a, ha, av⟩)
    ((open_hits oW).mem_nhds ⟨b, hb, bw⟩)) ?_
  rintro ⟨P, Q⟩ ⟨⟨a', ha', va⟩, ⟨b', hb', wb⟩⟩
  exact ⟨a'+b', subset_closure (AddSubgroup.mem_sup.mpr ⟨a', ha', b', hb', rfl⟩),
    sub (show (a', b') ∈ V ×ˢ W from ⟨va, wb⟩)⟩

/-- **Intersection is continuous at trivial intersections and closed sum at full closed sums.**
At a pair of closed real subgroups with trivial intersection, intersection is continuous in
the Chabauty topology. At a pair whose sum is dense in the real line, taking the closure of
the sum is continuous. Neither statement requires either input subgroup to be discrete.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem good_points (p : C × C) : (meet p = origin → ContinuousAt meet p) ∧
    (join p = line → ContinuousAt join p) := by
  constructor
  · intro e; apply convergence.mpr; constructor
    · intro K hc dis; exact (meet_miss K hc).mem_nhds dis
    · intro U _ ⟨x, m, inU⟩; rw [e] at m; change x = 0 at m; subst x
      exact Eventually.of_forall fun q => ⟨0, (carrier _).zero_mem, inU⟩
  · intro e; apply convergence.mpr; constructor
    · intro K _ dis; rw [e] at dis
      exact Eventually.of_forall fun q => Set.disjoint_left.mpr fun x _ hx =>
        Set.disjoint_left.mp dis (show x ∈ carrier line from trivial) hx
    · intro U op hit; exact (join_hit U op).mem_nhds hit

end Topology.RealChabauty
