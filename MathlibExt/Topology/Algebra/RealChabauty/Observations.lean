/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Subgroups
import Mathlib.Tactic

/-!
# Hit and miss observations on the closed subgroups
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

abbrev hits (U : Set ℝ) : Set C := {H | ((carrier H : Set ℝ) ∩ U).Nonempty}
abbrev misses (K : Set ℝ) : Set C := {H | Disjoint (carrier H : Set ℝ) K}

lemma open_hits {U : Set ℝ} (h : IsOpen U) : IsOpen (hits U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inr ⟨U, h, rfl⟩)
lemma open_misses {K : Set ℝ} (h : IsCompact K) : IsOpen (misses K) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inl ⟨K, h, rfl⟩)

lemma convergence {A : Type*} {l : Filter A} {s : A → C} {H : C} : Tendsto s l (𝓝 H) ↔
    (∀ K : Set ℝ, IsCompact K → H ∈ misses K → ∀ᶠ i in l, s i ∈ misses K) ∧
      ∀ U : Set ℝ, IsOpen U → H ∈ hits U → ∀ᶠ i in l, s i ∈ hits U := by
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]; constructor
  · intro h; exact ⟨fun K hc => h _ (.inl ⟨K, hc, rfl⟩), fun U ho => h _ (.inr ⟨U, ho, rfl⟩)⟩
  · rintro ⟨mk, hu⟩ _ (⟨K, hc, rfl⟩ | ⟨U, ho, rfl⟩)
    · exact mk K hc
    · exact hu U ho

lemma separating_ball {H : C} {x : ℝ} (hx : x ∉ carrier H) :
    ∃ r > 0, H ∈ misses (Metric.closedBall x r) := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (H.property.isOpen_compl.mem_nhds hx)
  refine ⟨r/2, half_pos hr, Set.disjoint_left.mpr fun z hz hball => ?_⟩
  exact sub (Metric.closedBall_subset_ball (half_lt_self hr) hball) hz

lemma incident_closed : IsClosed {p : C × ℝ | p.2 ∈ carrier p.1} := by
  apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; rintro ⟨H, x⟩ hx
  obtain ⟨r, hr, dis⟩ := separating_ball hx
  refine mem_of_superset (prod_mem_nhds ((open_misses (isCompact_closedBall x r)).mem_nhds dis)
    (Metric.ball_mem_nhds x hr)) ?_
  rintro ⟨G, z⟩ ⟨miss, hit⟩ hz
  exact Set.disjoint_left.mp miss hz (Metric.ball_subset_closedBall hit)

/-- **Distinct real closed subgroups have disjoint Chabauty neighborhoods.**
The topology given by hitting open subsets of the real line and missing compact subsets
is Hausdorff on the space of closed real subgroups.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem hausdorff : T2Space C := by
  have sep (H J : C) {x : ℝ} (hH : x ∈ carrier H) (hJ : x ∉ carrier J) :
      Disjoint (𝓝 H) (𝓝 J) := by
    obtain ⟨r, pos, dis⟩ := separating_ball hJ
    refine Filter.disjoint_iff.mpr ⟨_, (open_hits (Metric.isOpen_ball)).mem_nhds
      ⟨x, hH, Metric.mem_ball_self pos⟩, _,
      (open_misses (isCompact_closedBall x r)).mem_nhds dis, ?_⟩
    apply Set.disjoint_left.mpr; rintro G ⟨z, hz, hb⟩ hm
    exact Set.disjoint_left.mp hm hz (Metric.ball_subset_closedBall hb)
  apply t2Space_iff_disjoint_nhds.mpr; intro H J ne
  by_contra h; apply ne; apply ext'; ext x; constructor
  · exact fun hH => by_contra fun hJ => h (sep H J hH hJ)
  · exact fun hJ => by_contra fun hH => h (sep J H hJ hH).symm

end Topology.RealChabauty
