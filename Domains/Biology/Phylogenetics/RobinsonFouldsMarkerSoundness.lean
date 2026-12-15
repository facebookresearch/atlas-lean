/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMeasuredDistance

/-!
# Recovering a triple cover from an RF distance witness

The original decision predicate quantifies over all bijections of its actual
leaf subtypes. Transport each such witness to the typed leaf identities, then
apply the arbitrary-bijection lower bound for the nontrivial sides.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

private theorem anchor_from_tags {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (h : ∀ v, leafTag triple (e v) = leafTag triple v) :
    e anchor = anchor := by
  have he := h anchor
  cases hz : e anchor with
  | inl u => cases u; rfl
  | inr t =>
    rw [hz] at he
    cases t <;> simp [anchor, leafTag] at he

private theorem enoughLeaves {n m : ℕ} (hn : 3 ≤ n) (hs : n ≤ 3 * m) :
    15 ≤ Fintype.card (LeafId n m) := by
  simp only [LeafId, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  omega

/-- **The no-case of the reduction on the exact input trees.** A consistent leaf bijection
within the stated RF budget supplies a cover by exactly `q` triple slots. The result covers
bijective matchings that split copies as well as those that move whole gadgets.

Source: derived here. -/
theorem exactCover_of_markerDistance {n m q : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (htriple : ∀ j, Function.Injective (triple j)) (hn : n = 3 * q) (hmin : 3 ≤ n)
    (hs : n ≤ 3 * m) (h : DistanceAtMost (unitMarkerTree triple false) (unitMarkerTree triple true)
      ((2 * (2 * (3 * m - n) + q) : ℕ) : ℤ)) :
    ∃ B : Finset (Fin m), B.card = q ∧
      ∀ x : Fin n, ∃! j, j ∈ B ∧ ∃ k, triple j k = x := by
  classical
  obtain ⟨e, he, hd⟩ := h
  have hn0 : 0 < n := by omega
  let L := leafEquiv triple false hn0
  let R := leafEquiv triple true hn0
  let E := L.trans (e.trans R.symm)
  have hR (x : LeafId n m) : R (E x) = e (L x) := R.apply_symm_apply _
  have tags (x : LeafId n m) : leafTag triple (E x) = leafTag triple x := by
    apply numericLeafLabel_injective
    have hl := designatedLeaf_label triple false x
    have hr := designatedLeaf_label triple true (E x)
    change leafLabel _ (L x) = _ at hl
    change leafLabel _ (R (E x)) = _ at hr
    rw [hR] at hr
    exact hr.symm.trans ((he (L x)).symm.trans hl)
  let G := graph (unitMarkerTree triple false)
  let H := graph (unitMarkerTree triple true)
  have hr := ordinaryRF_relabel G H L (fun l => l.val) (fun l => (e l).val)
  have hre : ordinaryRF G H
      (fun x : LeafId n m => vertexToCode triple (leafVertex x))
      (fun x : LeafId n m => vertexToCode triple (leafVertex (E x))) =
      ordinaryRF G H (fun l : Leaf (unitMarkerTree triple false) => l.val)
        (fun l : Leaf (unitMarkerTree triple false) => (e l).val) := by
    have ht : (fun x : LeafId n m => vertexToCode triple (leafVertex (E x))) =
        (fun l => (e l).val) ∘ L := by
      funext x
      exact congrArg (fun l : Leaf (unitMarkerTree triple true) => l.val) (hR x)
    rw [ht]
    exact hr
  have hRF := unitMarker_ordinaryRF_eq_catalogue triple E (anchor_from_tags triple E tags)
    (enoughLeaves hmin hs)
  rw [hre] at hRF
  change (ordinaryRF G H (fun l : Leaf (unitMarkerTree triple false) => l.val)
    (fun l : Leaf (unitMarkerTree triple false) => (e l).val) : ℤ) ≤ _ at hd
  rw [hRF] at hd
  have hc : (differingNontrivialSides E).card ≤ 2 * (2 * (3 * m - n) + q) := by
    exact_mod_cast hd
  exact ⟨brokenBranches E, exactCover_of_catalogueBound triple E tags htriple hn hs hc⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
