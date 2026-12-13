/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Localization
import Mathlib.Tactic

/-!
# The connected component of a point after deleting a product of subsets
-/

public noncomputable section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
variable (A : ∀ i, Set (X i)) (x : ∀ i, X i)

/-- **Two active connected factors leave the whole surviving component block connected.**
In an arbitrary product, consider a point outside a deleted box, and take the ordinary
connected component of each coordinate in its ambient factor. If two distinct such components
contain values outside their respective deleted sets, the connected component through the point
in the surviving subspace is the product of the coordinate components minus the deleted box.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem component_two (hx : x ∉ univ.pi A)
    (two : ∃ i ∈ active (fun k => connectedComponent (x k)) A,
      ∃ j ∈ active (fun k => connectedComponent (x k)) A, i ≠ j) :
    connectedComponentIn (univ.pi A)ᶜ x =
      (univ.pi fun i => connectedComponent (x i)) \ univ.pi A := by
  rw [local_component, connectedComponent_pi]; exact
    (preconnected (fun _ => isPreconnected_connectedComponent) two).connectedComponentIn
      ⟨fun _ _ => mem_connectedComponent, hx⟩

open Classical in
/-- **A sole active connected factor determines the remaining components of a deleted box.**
If every coordinate component except possibly the one at $k$ is contained in its deleted set,
the component through $x$ outside the box is a product. At $k$ take the component of $x_k$
in the complement of the deleted set in that factor; elsewhere take the full ambient
coordinate components. If $x$ is itself deleted the formula gives the empty set.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem component_one (k : ι)
    (only : ∀ j, j ≠ k → connectedComponent (x j) ⊆ A j) :
    connectedComponentIn (univ.pi A)ᶜ x = univ.pi (update (fun i => connectedComponent (x i)) k
      (connectedComponentIn (A k)ᶜ (x k))) := by
  let C (i : ι) := connectedComponent (x i)
  rw [local_component, connectedComponent_pi]
  change connectedComponentIn (univ.pi C \ univ.pi A) x = _
  rw [one_factor C A k only, relative_components]
  congr 1; funext i; by_cases h : i = k
  · subst i; simp only [update_self]; exact (local_component (A k)ᶜ (x k)).symm
  · simp only [update_of_ne h]; exact isPreconnected_connectedComponent.connectedComponentIn
      mem_connectedComponent

end Topology.RectangularDeletion
