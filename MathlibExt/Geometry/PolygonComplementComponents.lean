/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Clopen

/-!
# Counting components covered by two families of cells

In the slab proof for a polygon boundary, the cells on each side are connected through shared
walls. A cell can carry both labels: the component *upper* bound does not need the two sides
to be disjoint. The lemmas here isolate this topological counting step from the planar proof.

## Reference

J. Erickson, [*Simple Polygons*, §1.2, Lemma ≤2, p. 3](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/01-simple-polygons.pdf#page=3).
-/

public section

namespace EuclideanGeometry

open Set

variable {X : Type*} [TopologicalSpace X]

private noncomputable def componentFamily (s : Set X) : Set (Set X) := connectedComponentIn s '' s

private noncomputable def componentFamilyEquiv (s : Set X) :
    ConnectedComponents s ≃ componentFamily s := by
  let f : ConnectedComponents s → componentFamily s := fun c =>
    Quotient.liftOn c (fun x : s => ⟨connectedComponentIn s x, x.val, x.property, rfl⟩)
      (fun x y (h : connectedComponent x = connectedComponent y) => Subtype.ext (by
        simpa only [connectedComponentIn_eq_image x.property,
          connectedComponentIn_eq_image y.property] using congrArg (Subtype.val '' ·) h))
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have he : connectedComponentIn s x = connectedComponentIn s y := congrArg Subtype.val hab
    rw [connectedComponentIn_eq_image x.property, connectedComponentIn_eq_image y.property] at he
    exact ConnectedComponents.coe_eq_coe.mpr (Set.image_val_inj.mp he)
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨ConnectedComponents.mk (⟨x, hx⟩ : s), rfl⟩

private theorem image_components_le_one {s t : Set X} (ht : IsPreconnected t) (hsub : t ⊆ s) :
    (connectedComponentIn s '' t).encard ≤ 1 := by
  apply encard_le_one_iff.mpr
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact connectedComponentIn_eq (ht.subset_connectedComponentIn hx hsub hy)

private theorem componentFamily_union_le_two {u v : Set X} (hu : IsPreconnected u)
    (hv : IsPreconnected v) : (componentFamily (u ∪ v)).encard ≤ 2 := by
  unfold componentFamily
  rw [image_union]
  calc
    _ ≤ _ := encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (image_components_le_one hu subset_union_left)
      (image_components_le_one hv subset_union_right)
    _ = 2 := rfl

private theorem componentFamily_cells_le_two {ι κ : Type*} (left : ι → Set X)
    (right : κ → Set X) (hl : ∀ i, IsPreconnected (left i)) (hr : ∀ j, IsPreconnected (right j))
    (hLeft : ∀ i j, Relation.ReflTransGen (fun a b => (left a ∩ left b).Nonempty) i j)
    (hRight : ∀ i j, Relation.ReflTransGen (fun a b => (right a ∩ right b).Nonempty) i j) :
    (componentFamily ((⋃ i, left i) ∪ (⋃ j, right j))).encard ≤ 2 :=
  componentFamily_union_le_two (IsPreconnected.iUnion_of_reflTransGen hl hLeft)
    (IsPreconnected.iUnion_of_reflTransGen hr hRight)

/-- **Two preconnected pieces give at most two components.** Overlap and empty pieces are
allowed. The estimate is on the components of the union, not on the number of cells. -/
theorem connectedComponents_union_le_two {u v : Set X} (hu : IsPreconnected u)
    (hv : IsPreconnected v) : ENat.card (ConnectedComponents ↥(u ∪ v)) ≤ 2 :=
  (ENat.card_congr (componentFamilyEquiv (u ∪ v))).trans_le
    ((ENat.card_coe_set_eq _).trans_le (componentFamily_union_le_two hu hv))

/-- **Wall-connected cell families.** If each label covers preconnected cells and its cell
intersection graph is connected by finite chains, their combined union has at most two
components. The intersection is required to contain a point; adjacent closures alone do not
suffice. The two index types need not be inhabited or disjoint. -/
theorem connectedComponents_cells_le_two {ι κ : Type*} (left : ι → Set X) (right : κ → Set X)
    (hl : ∀ i, IsPreconnected (left i)) (hr : ∀ j, IsPreconnected (right j))
    (hLeft : ∀ i j, Relation.ReflTransGen (fun a b => (left a ∩ left b).Nonempty) i j)
    (hRight : ∀ i j, Relation.ReflTransGen (fun a b => (right a ∩ right b).Nonempty) i j) :
    ENat.card (ConnectedComponents ↥((⋃ i, left i) ∪ (⋃ j, right j))) ≤ 2 :=
  (ENat.card_congr (componentFamilyEquiv _)).trans_le
    ((ENat.card_coe_set_eq _).trans_le (componentFamily_cells_le_two left right hl hr hLeft hRight))

end EuclideanGeometry
