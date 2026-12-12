/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayTrace
import Mathlib.Data.Fintype.Sum

/-! # The interval partition for Selfridge–Conway

The main pieces and the scraps constitute one common partition of the
cake. Its nonempty cells have unique owners. A player may receive two
cells and need not receive a connected share.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83.
-/

@[expose] public section

set_option autoImplicit false

open Function Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.SelfridgeConway

/-- A cell of the shared partition, indexed by its stage and piece number.

Derived here by joining the two three-piece lists without identifying their indices.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, p. 81. -/
noncomputable def Run.segment (ρ : Run) (V : Fin 3 → RWValuation) : Fin 3 ⊕ Fin 3 → Set ℝ :=
  Sum.elim (ρ.firstPiece V) (ρ.scrapPiece V)

open Classical in
/-- Indices of the actual nonempty cells. An empty scrap slot does not
count as a piece of the cake. A singleton endpoint is kept if it is a cell.

Derived here by filtering the six possible slots by set nonemptiness.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81, 83. -/
noncomputable def Run.nonemptySegments (ρ : Run) (V : Fin 3 → RWValuation) :
    Finset (Fin 3 ⊕ Fin 3) :=
  Finset.univ.filter fun j => (ρ.segment V j).Nonempty

/-- Every cell is an interval, with the protocol's convention that only the
cell at the left edge of the cake is closed on the left.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81, 83, with null endpoints
assigned disjointly in the Robertson–Webb model. -/
theorem Run.segment_eq_cell (ρ : Run) (V : Fin 3 → RWValuation) (j : Fin 3 ⊕ Fin 3) :
    ∃ (closed : Bool) (l r : ℝ), ρ.segment V j = cell closed l r := by
  rcases j with m | n
  · by_cases hm : m = ρ.top
    · subst m
      exact ⟨_, _, _, trimmedPiece_self _ _ _⟩
    · exact ⟨_, _, _, trimmedPiece_of_ne _ _ hm⟩
  · exact ⟨_, _, _, rfl⟩

/-- The nonempty cells partition the entire cake: filtering out empty slots
neither changes the union nor introduces overlaps.

Derived here by restricting the existing stage partition to its nonempty cells.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–82. -/
theorem Run.IsLegal.isCakePartition_nonemptySegments {ρ : Run} {V : Fin 3 → RWValuation}
    (h : ρ.IsLegal V) : IsCakePartition (fun j : ρ.nonemptySegments V => ρ.segment V j) := by
  classical
  have hparts : IsCakePartition (ρ.segment V) := isCakePartition_stage h.top_isLargest (ρ.pick 2)
  refine ⟨fun j => hparts.1 j, fun a b hab => hparts.2.1 (fun e => hab (Subtype.ext e)), ?_⟩
  rw [← hparts.2.2]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    have hm : j ∈ ρ.nonemptySegments V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hj⟩
    exact ⟨⟨j, hm⟩, hj⟩

/-- Each nonempty cell has exactly one owner. The two picking maps give
existence; a nonempty cell cannot lie in two disjoint shares.

Derived here from the legal picks and the allocation partition theorem.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–82. -/
theorem Run.IsLegal.segment_existsUnique_owner {ρ : Run} {V : Fin 3 → RWValuation}
    (h : ρ.IsLegal V) (j : ρ.nonemptySegments V) :
    ∃! i, ρ.segment V j ⊆ ρ.allocation V i := by
  classical
  have hE : ∃ i, ρ.segment V j ⊆ ρ.allocation V i := by
    rcases j with ⟨m | m, _⟩
    · obtain ⟨i, hi⟩ := h.pick_injective.bijective_of_finite.surjective m
      refine ⟨i, ?_⟩
      change ρ.firstPiece V m ⊆ ρ.firstPiece V (ρ.pick i) ∪ ρ.scrapPiece V (ρ.scrapPick i)
      rw [hi]
      exact subset_union_left
    · obtain ⟨i, hi⟩ := h.scrapPick_injective.bijective_of_finite.surjective m
      refine ⟨i, ?_⟩
      change ρ.scrapPiece V m ⊆ ρ.firstPiece V (ρ.pick i) ∪ ρ.scrapPiece V (ρ.scrapPick i)
      rw [hi]
      exact subset_union_right
  obtain ⟨i, hi⟩ := hE
  refine ⟨i, hi, fun k hk => ?_⟩
  by_contra hki
  have hn := (Finset.mem_filter.mp j.property).2
  obtain ⟨x, hx⟩ := hn
  exact (Set.disjoint_left.mp (h.isCakePartition_allocation.2.1 hki)) (hk hx) (hi hx)

open Classical in
/-- With a strict trim there are at most six nonempty cells. On a tie there
are at most three, because the scrap slots are all empty.

Derived here by counting actual cells rather than using the number of distinct cut answers.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83. -/
theorem Run.IsLegal.card_nonemptySegments_le {ρ : Run} {V : Fin 3 → RWValuation}
    (h : ρ.IsLegal V) : (ρ.nonemptySegments V).card ≤ if Trims V ρ.top then 6 else 3 := by
  classical
  split_ifs with ht
  · simpa using Finset.card_le_univ (ρ.nonemptySegments V)
  · let main := (Finset.univ : Finset (Fin 3)).image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
    have hs : ρ.nonemptySegments V ⊆ main := by
      intro j hj
      rcases j with m | n
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · have hnon := (Finset.mem_filter.mp hj).2
        have hsub := scrapPieces_subset_scraps h.top_isLargest (ρ.pick 2) n
        rw [scraps_eq_empty ht, subset_empty_iff] at hsub
        exact (hnon.ne_empty hsub).elim
    exact (Finset.card_le_card hs).trans (by simpa [main] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
        (f := (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3))))

/-- The Selfridge–Conway proof with an explicit cut trace and common interval
partition. For every valuation profile a legal run uses at most five cut
calls and at most six nonempty interval cells; the three shares partition
the whole cake, are envy-free, and are proportional.

Derived here by combining the cut-call and cell bounds with the existing
whole-allocation correctness theorem, not with first-stage envy alone.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83. -/
theorem exists_selfridgeConway_certificate (V : Fin 3 → RWValuation) :
    ∃ ρ : Run, ρ.IsLegal V ∧ (∀ q ∈ ρ.cutTrace V, q.IsValid V) ∧
      (ρ.cutTrace V).length ≤ 5 ∧ (ρ.nonemptySegments V).card ≤ 6 ∧
      IsCakePartition (fun j : ρ.nonemptySegments V => ρ.segment V j) ∧
      (∀ j : ρ.nonemptySegments V,
        (∃ (closed : Bool) (l r : ℝ), ρ.segment V j = cell closed l r) ∧
        (∃! i, ρ.segment V j ⊆ ρ.allocation V i)) ∧
      IsCakePartition (ρ.allocation V) ∧ IsEnvyFree V (ρ.allocation V) ∧
      IsProportional V (ρ.allocation V) := by
  obtain ⟨ρ, h⟩ := exists_isLegal V
  have hc := h.card_nonemptySegments_le
  have h6 : (ρ.nonemptySegments V).card ≤ 6 := by
    split_ifs at hc <;> omega
  exact ⟨ρ, h, h.cutTrace_valid, ρ.length_cutTrace_le V, h6, h.isCakePartition_nonemptySegments,
    fun j => ⟨ρ.segment_eq_cell V j, h.segment_existsUnique_owner j⟩,
    h.isCakePartition_allocation, h.isEnvyFree_allocation, h.isProportional_allocation⟩

end MathlibExt.GameTheory.FairDivision.SelfridgeConway
