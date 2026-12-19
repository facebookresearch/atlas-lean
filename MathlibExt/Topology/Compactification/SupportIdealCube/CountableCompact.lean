/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.Blocks
import Mathlib.Tactic

/-!
# Countable compactness measures countable unions in the ideal
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

variable {J : Ideal (Set A)}

lemma block_capture (h : ClosedUnderUnions J) (u : ℕ → X(J)) :
    ∃ D ∈ J, ∀ n, support (u n).val ⊆ D :=
  ⟨_, h (fun n => support (u n).val) (fun n => (u n).property),
    fun n => subset_iUnion (fun k => support (u k).val) n⟩

lemma countably_compact (h : ClosedUnderUnions J) : CountablyCompactSpace X(J) := by
  constructor; apply IsCountablyCompact.of_seq_clusterPt; intro u _
  obtain ⟨D, hD, capture⟩ := block_capture h u
  obtain ⟨p, _, hp⟩ := (compact_block_in D hD).exists_mapClusterPt_of_frequently
    (l := atTop) (f := u) (Eventually.of_forall capture).frequently
  exact ⟨p, trivial, hp⟩

lemma countable_unions (c : CountablyCompactSpace X(J)) : ClosedUnderUnions J := by
  classical
  intro s hs
  let T (n : ℕ) := ⋃ i ∈ Finset.range n, s i
  have small (n) : T n ∈ J := Ideal.biSup_finset_mem_iff.mpr (fun i _ => hs i)
  let u (n : ℕ) : X(J) := ⟨(T n).boolIndicator, by
    simpa only [preimage_boolIndicator_true] using small n⟩
  have lim : Tendsto (fun n => (u n).val) atTop (𝓝 (⋃ n, s n).boolIndicator) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_nhds_of_eventually_eq
    by_cases mem : i ∈ ⋃ n, s n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp mem
      filter_upwards [eventually_gt_atTop n] with k hk
      have hit : i ∈ T k := mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hk, hn⟩
      exact (((T k).mem_iff_boolIndicator i).mp hit).trans
        (((⋃ n, s n).mem_iff_boolIndicator i).mp mem).symm
    · exact Eventually.of_forall fun n => (((T n).notMem_iff_boolIndicator i).mp
        (by rintro d; obtain ⟨k, _, hi⟩ := mem_iUnion₂.mp d
            exact mem (mem_iUnion.mpr ⟨k, hi⟩))).trans
          (((⋃ n, s n).notMem_iff_boolIndicator i).mp mem).symm
  obtain ⟨p, _, cl⟩ :=
    c.isCountablyCompact_univ.seq_clusterPt u (Eventually.of_forall fun _ => trivial)
  have cluster : MapClusterPt p.val atTop (fun n => (u n).val) :=
    MapClusterPt.continuousAt_comp continuous_subtype_val.continuousAt cl
  have eq : p.val = (⋃ n, s n).boolIndicator := by
    exact eq_of_nhds_neBot (cluster.clusterPt.mono lim)
  simpa only [eq, support, preimage_boolIndicator_true] using p.property

/-- **Countable compactness of an ideal-supported cube is exactly countable-union closure.**
The supported Boolean functions form a countably compact subspace if and only if a countable
union of members of their support ideal again belongs to the ideal. Equivalently, every
sequence of supported points is contained in one subcube obtained by allowing all coordinates
in a single member of the ideal and fixing every other bit to false.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem union_criterion (J : Ideal (Set A)) :
    (CountablyCompactSpace X(J) ↔ ClosedUnderUnions J) ∧
    (ClosedUnderUnions J ↔ ∀ u : ℕ → X(J), ∃ D ∈ J, ∀ n, support (u n).val ⊆ D) := by
  refine ⟨⟨countable_unions, countably_compact⟩, ⟨block_capture, ?_⟩⟩
  intro cover s hs
  let u (n : ℕ) : X(J) := ⟨(s n).boolIndicator, by
    simpa only [preimage_boolIndicator_true] using hs n⟩
  obtain ⟨D, hD, hd⟩ := cover u; apply J.lower _ hD; apply iUnion_subset; intro n
  simpa only [support, u, preimage_boolIndicator_true] using hd n

end Topology.SupportIdealCube
