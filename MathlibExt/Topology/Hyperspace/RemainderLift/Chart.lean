/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.RemainderLift.Labels
import Mathlib.Tactic

/-!
# A compact chart recording occupancy and isolated labels
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

abbrev tag (F : Finset D) : H → Bool := ({label F} : Set H).boolIndicator
lemma tag_cont (F : Finset D) : Continuous (tag F) :=
  (continuous_boolIndicator_iff_isClopen _).mpr ⟨isClosed_singleton, label_open F⟩
omit [DiscreteTopology D] in
lemma tag_true (F : Finset D) (K : H) : tag F K = true ↔ K = label F :=
  (mem_iff_boolIndicator _ _).symm
abbrev chart (K : H) : B × (Finset D → Bool) := (readBits K, fun F => tag F K)
lemma chart_cont : Continuous (chart (D := D)) := read_cont.prodMk (continuous_pi tag_cont)
lemma chart_inj : Injective (chart (D := D)) := by
  intro K L e
  have a : readBits K = readBits L := congrArg Prod.fst e
  have t (F : Finset D) : tag F K = tag F L := congrArg (fun z : B × (Finset D → Bool) => z.2 F) e
  rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
  · exact ((tag_true F L).mp ((t F).symm.trans ((tag_true ..).mpr rfl))).symm
  rcases either_label L with ⟨F, rfl⟩ | ⟨c, rfl⟩
  · exact (tag_true ..).mp ((t F).trans ((tag_true ..).mpr rfl))
  · simp only [read_anchor] at a; rw [a]

/-- **Occupancy bits and isolated-label tests give a closed chart of the entire Vietoris space.**
For a discrete base, record which ordinary points a compact set contains, along with one bit
for equality to each finite label. This is a closed embedding into the product of the two
Boolean cubes. The compact set containing infinity with prescribed ordinary bits returns
exactly those bits; the occupancy of a finite label is its characteristic function.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem closed_chart : IsClosedEmbedding (chart (D := D)) ∧
    (∀ b : B, readBits (anchor b) = b) ∧ ∀ F : Finset D, readBits (label F) = bits F :=
  ⟨chart_cont.isClosedEmbedding chart_inj, read_anchor, read_label⟩

lemma anchor_cont : Continuous (anchor (D := D)) := by
  apply closed_chart.1.isEmbedding.continuous_iff.mpr
  have e : chart ∘ (anchor (D := D)) = fun b => (b, fun _ => false) := by
    funext b; apply Prod.ext (read_anchor b); funext F
    apply Bool.eq_false_iff.mpr; exact fun h => disjoint_marks F b ((tag_true ..).mp h).symm
  rw [e]; exact continuous_id.prodMk continuous_const

/-- **The infinity-containing part is a closed marked copy of the Boolean cube.**
Adjoining infinity to the ordinary points selected by any Boolean function embeds the cube
as a closed subspace. Its image consists exactly of the compact sets that contain infinity.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem marked_remainder : IsClosedEmbedding (anchor (D := D)) ∧
    range (anchor (D := D)) = {K : H | (∞ : OnePoint D) ∈ K} := by
  refine ⟨anchor_cont.isClosedEmbedding anchor_inj, ?_⟩; ext K; constructor
  · rintro ⟨b, rfl⟩; exact inf_anchor b
  · intro inf; rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
    · exact (inf_label F inf).elim
    · exact mem_range_self b

lemma finite_off (s : Set H) (cs : IsClosed s) (away : ∀ b : B, anchor b ∉ s) :
    (label ⁻¹' s).Finite := by
  classical
  have op (p : s) : IsOpen ({p.val} : Set H) := by
    rcases either_label p.val with ⟨F, e⟩ | ⟨b, e⟩
    · rw [e]; exact label_open F
    · exact (away b (e ▸ p.property)).elim
  obtain ⟨F, cover⟩ := cs.isCompact.elim_finite_subcover (fun p : s => {p.val}) op
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩)
  have small : s.Finite := (F.finite_toSet.image Subtype.val).subset (by
    intro x hx; obtain ⟨p, hp, e⟩ := mem_iUnion₂.mp (cover hx); exact ⟨p, hp, e.symm⟩)
  exact small.preimage label_inj.injOn

end Topology.VietorisLift
