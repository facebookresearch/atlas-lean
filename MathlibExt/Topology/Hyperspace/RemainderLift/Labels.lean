/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# The two kinds of compact sets in the one-point space
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

abbrev bits (F : Finset D) : B := (F : Set D).boolIndicator
abbrev label (F : Finset D) : H :=
  ⟨OnePoint.some '' (F : Set D), (F.finite_toSet.image _).isCompact⟩

abbrev anchor (b : B) : H := ⟨insert ∞ (OnePoint.some '' (b ⁻¹' {true})), by
  apply IsClosed.isCompact
  exact (OnePoint.isClosed_iff_of_mem (mem_insert ..)).mpr (isClosed_discrete _)⟩

abbrev readBits (K : H) : B := (((↑) : D → OnePoint D) ⁻¹' (K : Set (OnePoint D))).boolIndicator

omit [DiscreteTopology D] in
lemma label_mem (F : Finset D) (d : D) : (d : OnePoint D) ∈ label F ↔ d ∈ F :=
  OnePoint.coe_injective.mem_set_image
lemma anchor_mem (b : B) (d : D) : (d : OnePoint D) ∈ anchor b ↔ b d = true := by
  change _ ∈ insert ∞ (_ '' _) ↔ _; simp [OnePoint.coe_injective.mem_set_image]
omit [DiscreteTopology D] in
lemma inf_label (F : Finset D) : (∞ : OnePoint D) ∉ label F := infty_notMem_image_coe
lemma inf_anchor (b : B) : (∞ : OnePoint D) ∈ anchor b := mem_insert ..

omit [DiscreteTopology D] in
lemma read_label (F : Finset D) : readBits (label F) = bits F := by
  funext d; apply Bool.eq_iff_iff.mpr; simp only [readBits, bits, ← mem_iff_boolIndicator,
    mem_preimage]; exact label_mem F d
lemma read_anchor (b : B) : readBits (anchor b) = b := by
  funext d; apply Bool.eq_iff_iff.mpr; simp only [readBits, ← mem_iff_boolIndicator, mem_preimage]
  exact anchor_mem b d
omit [DiscreteTopology D] in
lemma label_inj : Injective (label (D := D)) := by
  intro F G e; ext d; rw [← label_mem, ← label_mem, e]
lemma anchor_inj : Injective (anchor (D := D)) := LeftInverse.injective read_anchor

lemma either_label (K : H) : (∃ F, K = label F) ∨ (∃ b, K = anchor b) := by
  classical by_cases inf : ∞ ∈ K
  · right; refine ⟨readBits K, ?_⟩; ext z; induction z using OnePoint.rec with
    | infty => exact iff_of_true inf (inf_anchor _)
    | coe d =>
      exact (mem_iff_boolIndicator (((↑) : D → OnePoint D) ⁻¹' (K : Set _)) d).trans
        (anchor_mem (readBits K) d).symm
  · left
    have small : (((↑) : D → OnePoint D) ⁻¹' (K : Set _)).Finite :=
      ((OnePoint.isClosed_iff_of_notMem inf).mp K.isCompact.isClosed).2.finite_of_discrete
    refine ⟨small.toFinset, ?_⟩; ext z; induction z using OnePoint.rec with
    | infty => exact iff_of_false inf (inf_label _)
    | coe d => exact small.mem_toFinset.symm.trans (label_mem _ _).symm

lemma disjoint_marks (F : Finset D) (b : B) : label F ≠ anchor b :=
  fun h => inf_label F (h ▸ inf_anchor b)

lemma read_cont : Continuous (readBits (D := D)) := by
  apply continuous_pi; intro d
  let U := {K : H | (d : OnePoint D) ∈ K}
  have eq : U = {K : H | ((K : Set (OnePoint D)) ∩ {↑d}).Nonempty} := by ext K; simp [U]
  have op : IsOpen ({(d : OnePoint D)} : Set (OnePoint D)) := by
    simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({d} : Set D))
  have cl : IsClopen U := eq ▸ ⟨Compacts.isClosed_inter_nonempty_of_isClosed isClosed_singleton,
    Compacts.isOpen_inter_nonempty_of_isOpen op⟩
  exact (continuous_boolIndicator_iff_isClopen U).mpr cl

lemma label_open (F : Finset D) : IsOpen ({label F} : Set H) := by
  classical
  have eq : {label F} = {K : H | (K : Set (OnePoint D)) ⊆ (label F : Set _)} ∩
      ⋂ d ∈ F, {K : H | readBits K d = true} := by
    ext K; simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro rfl; refine ⟨Subset.rfl, fun d hd => ?_⟩
      rw [read_label]; exact (mem_iff_boolIndicator ..).mp hd
    · rintro ⟨sub, has⟩; apply SetLike.coe_injective; apply Subset.antisymm sub
      rintro _ ⟨d, hd, rfl⟩; exact (mem_iff_boolIndicator ..).mpr (has d hd)
  rw [eq]
  refine (Compacts.isOpen_subsets_of_isOpen (OnePoint.isOpenMap_coe _ (isOpen_discrete _))).inter ?_
  apply isOpen_biInter_finset; intro d _; exact (isOpen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply d).comp read_cont)

/-- **Finite labels form a dense set of isolated points in the compact Vietoris hyperspace.**
For an infinite discrete space, a finite subset of the ordinary points, including the empty
subset, is an isolated compact set in the one-point space's Vietoris hyperspace. These labels
are dense, and every compact set is either such a label or consists of infinity together with
the ordinary points specified by a Boolean function.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem marks [Infinite D] : DenseRange (label (D := D)) ∧
    (∀ F : Finset D, IsOpen ({label F} : Set H)) ∧
    ∀ K : H, (∃ F, K = label F) ∨ (∃ b, K = anchor b) := by
  refine ⟨?_, label_open, either_label⟩
  have eq : range (label (D := D)) = {K : H | (K : Set (OnePoint D)).Finite ∧
      (K : Set (OnePoint D)) ⊆ range (@OnePoint.some D)} := by
    ext K; constructor
    · rintro ⟨F, rfl⟩; exact ⟨F.finite_toSet.image _, image_subset_range ..⟩
    · rintro ⟨_, sub⟩; rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
      · exact mem_range_self _
      · exact (infty_notMem_range_coe (sub (inf_anchor b))).elim
  intro K; rw [eq, Compacts.closure_finite_subsets]
  have : NoncompactSpace D := ⟨fun h => infinite_univ h.finite_of_discrete⟩
  exact fun _ _ => OnePoint.denseRange_coe _

end Topology.VietorisLift
