/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Sheets
import Mathlib.Tactic

/-!
# Restricting relative components to their ambient product blocks
-/

public noncomputable section
open Set Function
namespace Topology.RectangularDeletion

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

lemma local_component (S : Set Y) (x : Y) :
    connectedComponentIn S x = connectedComponentIn (connectedComponent x ∩ S) x := by
  apply Subset.antisymm _ (connectedComponentIn_mono _ inter_subset_right)
  by_cases hx : x ∈ S
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
    intro y hy; exact ⟨isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hx) hy, connectedComponentIn_subset S x hy⟩
  · rw [connectedComponentIn_eq_empty hx]; exact empty_subset _

lemma local_path (S : Set Y) (x : Y) :
    pathComponentIn S x = pathComponentIn (pathComponent x ∩ S) x := by
  apply Subset.antisymm _ (pathComponentIn_mono inter_subset_right)
  have sub : pathComponentIn S x ⊆ pathComponent x ∩ S := fun _ hz => ⟨hz.joined, hz.target_mem⟩
  intro y hy; exact (isPathConnected_pathComponentIn hy.source_mem).subset_pathComponentIn
    (mem_pathComponentIn_self hy.source_mem) sub hy

/-- **Relative connected components of a product set are products of relative components.**
For a product of arbitrary subsets, the connected component through a tuple is exactly the
product of the connected components in those subsets through the individual coordinates.
If the tuple is not a member, both sides are empty.

Source: Derived here for the component calculation in connection with O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
lemma relative_components (S : ∀ i, Set (X i)) (x : ∀ i, X i) :
    connectedComponentIn (univ.pi S) x = univ.pi (fun i => connectedComponentIn (S i) (x i)) := by
  apply Subset.antisymm
  · intro y hy i _; have hx := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    apply connectedComponentIn_mono _ (show (fun z : ∀ j, X j => z i) '' univ.pi S ⊆ S i by
      rintro _ ⟨z, hz, rfl⟩; exact hz i trivial)
    exact (continuous_apply i).continuousOn.mapsTo_connectedComponentIn hx hy
  · intro y hy
    have hx : x ∈ univ.pi S := fun i _ => connectedComponentIn_nonempty_iff.mp ⟨y i, hy i trivial⟩
    have pc := isPreconnected_univ_pi (fun i =>
      isPreconnected_connectedComponentIn (F := S i) (x := x i))
    apply pc.subset_connectedComponentIn
      (fun i _ => mem_connectedComponentIn (hx i trivial)) _ hy
    exact fun z hz i _ => connectedComponentIn_subset (S i) (x i) (hz i trivial)

lemma relative_paths (S : ∀ i, Set (X i)) (x : ∀ i, X i) :
    pathComponentIn (univ.pi S) x = univ.pi (fun i => pathComponentIn (S i) (x i)) := by
  ext y; constructor
  · intro h i _; exact (h.map (continuous_apply i).continuousOn).mono (by
      rintro _ ⟨z, hz, rfl⟩; exact hz i trivial)
  · intro h; exact JoinedIn.pi fun i => h i trivial

end Topology.RectangularDeletion
