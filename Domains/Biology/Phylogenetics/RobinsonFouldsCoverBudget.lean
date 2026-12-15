/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsCoverSwap
public import Domains.Biology.Phylogenetics.RobinsonFouldsMeasuredDistance
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod

/-!
# The matching supplied by a triple cover meets the RF budget

All complete occurrence sides match, every unselected branch matches, and both
cherries of each exchanged occurrence match. Counting these three disjoint
families suffices for the upper bound; no assertion about an unspecified
optimal matching is needed.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open scoped symmDiff

private theorem cherry_map_of_swap_slot {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ a, triple (pick a).1 (pick a).2 = a)
    (s : Slot n m) (b : Bool) (i : Fin 2) :
    (cherry s b i).map (coverLeafSwap triple pick hp).toEmbedding =
      cherry (swapSlot triple pick s) b i := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨k, hk, he⟩
  · intro hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_map.mpr ⟨position s k, Finset.mem_image.mpr ⟨k, hk, rfl⟩, rfl⟩

private theorem cover_pick_injective {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ a, triple (pick a).1 (pick a).2 = a) :
    Function.Injective pick := by
  intro a b h
  exact (hp a).symm.trans ((congrArg (fun j : Fin m × Fin 3 => triple j.1 j.2) h).trans (hp b))

private theorem swapped_right_eq {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ a, triple (pick a).1 (pick a).2 = a) (a : Fin n) :
    swapSlot triple pick (.inr (pick a)) = .inl a := by
  simp [swapSlot, hp a]

/-- **The catalogue upper bound.** A selected family of `q` branches containing one
chosen right occurrence of each element produces a consistent matching within the budget.

Source: derived here. -/
theorem catalogueBound_of_cover {n m q : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ a, triple (pick a).1 (pick a).2 = a)
    (selected : Finset (Fin m)) (hsel : ∀ a, (pick a).1 ∈ selected) (hcard : selected.card = q)
    (hsize : n ≤ 3 * m) : (differingNontrivialSides (coverLeafSwap triple pick hp)).card ≤
      2 * (2 * (3 * m - n) + q) := by
  classical
  let e := coverLeafSwap triple pick hp
  let A := (nontrivialSides false).map (mapSides e)
  let B : Finset (Finset (LeafId n m)) := nontrivialSides true
  let moved : Finset (Slot n m) := (Finset.univ : Finset (Fin n)).disjSum (Finset.univ.image pick)
  let indices : Finset (SideIndex n m) := (Finset.univ \ selected).disjSum
    ((Finset.univ : Finset (Slot n m)).disjSum (moved ×ˢ (Finset.univ : Finset (Fin 2))))
  let f (i : SideIndex n m) := mapSides e (nontrivialSide false i)
  have hf : Function.Injective f := (mapSides e).injective.comp (nontrivialSide_injective false)
  have hmatches : indices.image f ⊆ A ∩ B := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
    apply Finset.mem_image.mpr
    rcases i with j | s | ⟨s, k⟩
    · have hn : j ∉ selected := (Finset.mem_sdiff.mp (Finset.inl_mem_disjSum.mp hi)).2
      have hnot (a : Fin n) : (pick a).1 ≠ j := fun he => hn (he ▸ hsel a)
      refine ⟨.inl j, Finset.mem_univ _, ?_⟩
      exact (branch_map_coverSwap_of_unselected triple pick hp j hnot).symm
    · refine ⟨.inr (.inl (occurrenceSwap triple pick hp s)), Finset.mem_univ _, ?_⟩
      exact (occurrence_map_coverSwap triple pick hp s).symm
    · have hm : s ∈ moved := (Finset.mem_product.mp
        (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hi))).1
      cases s with
      | inl a =>
        refine ⟨.inr (.inr (.inr (pick a), k)), Finset.mem_univ _, ?_⟩
        exact (cherry_map_of_swap_slot triple pick hp (.inl a) false k).symm
      | inr j =>
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.inr_mem_disjSum.mp hm)
        refine ⟨.inr (.inr (.inl a, k)), Finset.mem_univ _, ?_⟩
        have hh := cherry_map_of_swap_slot triple pick hp (.inr (pick a)) true k
        rw [swapped_right_eq triple pick hp a] at hh
        exact hh.symm
  have hI := Finset.card_le_card hmatches
  rw [Finset.card_image_of_injective _ hf] at hI
  have hN : indices.card = (m - q) + (n + 3 * m) + 4 * n := by
    unfold indices moved
    rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_product, Finset.card_disjSum,
      Finset.card_image_of_injective _ (cover_pick_injective triple pick hp),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    simp only [Finset.card_univ, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hA : A.card = m + 3 * (n + 3 * m) := by simp [A, nontrivialSides_card]
  have hB : B.card = A.card := by
    rw [hA]
    exact nontrivialSides_card true
  have hdiff := Finset.card_sdiff_add_card_inter A B
  rw [hA] at hdiff
  rw [hN] at hI
  have hq : q ≤ m := by
    rw [← hcard]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (s := selected))
  change (A ∆ B).card ≤ _
  rw [symmDiff_card_eq_two_missing A B hB.symm]
  omega

private theorem coverEnoughLeaves {n m : ℕ} (hn : 3 ≤ n) (hm : n ≤ 3 * m) :
    15 ≤ Fintype.card (LeafId n m) := by
  simp only [LeafId, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  omega

/-- **A triple cover gives a witness on the original encoded RF inputs.**

Source: derived here from the swap-along-a-cover idea in Chaudhary et al., Additional file 1, §1. -/
theorem markerDistance_of_cover {n m q : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (pick : Fin n → Fin m × Fin 3) (hp : ∀ a, triple (pick a).1 (pick a).2 = a)
    (selected : Finset (Fin m)) (hsel : ∀ a, (pick a).1 ∈ selected) (hcard : selected.card = q)
    (hmin : 3 ≤ n) (hs : n ≤ 3 * m) :
    DistanceAtMost (unitMarkerTree triple false) (unitMarkerTree triple true)
      ((2 * (2 * (3 * m - n) + q) : ℕ) : ℤ) := by
  classical
  have hn0 : 0 < n := by omega
  let E := coverLeafSwap triple pick hp
  let L := leafEquiv triple false hn0
  let R := leafEquiv triple true hn0
  let e := L.symm.trans (E.trans R)
  have he (x : LeafId n m) : e (L x) = R (E x) := by simp [e]
  refine ⟨e, ?_, ?_⟩
  · intro l
    obtain ⟨x, rfl⟩ := L.surjective l
    rw [he]
    have hl := designatedLeaf_label triple false x
    have hr := designatedLeaf_label triple true (E x)
    change leafLabel _ (L x) = _ at hl
    change leafLabel _ (R (E x)) = _ at hr
    rw [hl, hr, coverLeafSwap_preserves_tags]
  · let G := graph (unitMarkerTree triple false)
    let H := graph (unitMarkerTree triple true)
    have hR := ordinaryRF_relabel G H L (fun l => l.val) (fun l => (e l).val)
    have ht : (fun x : LeafId n m => vertexToCode triple (leafVertex (E x))) =
        (fun l => (e l).val) ∘ L := by
      funext x
      exact congrArg (fun l : Leaf (unitMarkerTree triple true) => l.val) (he x).symm
    have hd := unitMarker_ordinaryRF_eq_catalogue triple E (by rfl) (coverEnoughLeaves hmin hs)
    rw [ht] at hd
    have hd' := hR.symm.trans hd
    change (ordinaryRF G H (fun l : Leaf (unitMarkerTree triple false) => l.val)
      (fun l : Leaf (unitMarkerTree triple false) => (e l).val) : ℤ) ≤ _
    rw [hd']
    exact_mod_cast catalogueBound_of_cover triple pick hp selected hsel hcard hs

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
