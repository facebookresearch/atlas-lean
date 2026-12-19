/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Criterion
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-!
# Exact connected and path components on deleting one coordinate level
-/

public noncomputable section
open Set Function
namespace Topology.RectangularDeletion

private lemma line_side (a u : ℝ) (hu : a < u) :
    connectedComponentIn ({a}ᶜ : Set ℝ) u = Ioi a ∧ pathComponentIn ({a}ᶜ : Set ℝ) u = Ioi a := by
  have sub : Ioi a ⊆ ({a}ᶜ : Set ℝ) := fun _ h => (ne_of_gt h)
  have pc := (convex_Ioi a : Convex ℝ (Ioi a)).isPathConnected ⟨u, hu⟩
  have cu : connectedComponentIn ({a}ᶜ : Set ℝ) u ⊆ Ioi a := by
    intro v hv; by_contra hn
    have bad := isPreconnected_connectedComponentIn.Icc_subset hv
      (mem_connectedComponentIn (sub hu)) (show a ∈ Icc v u from ⟨le_of_not_gt hn, hu.le⟩)
    exact connectedComponentIn_subset _ _ bad rfl
  have pu : pathComponentIn ({a}ᶜ : Set ℝ) u ⊆ connectedComponentIn ({a}ᶜ : Set ℝ) u :=
    (isPathConnected_pathComponentIn (sub hu)).isConnected.2.subset_connectedComponentIn
      (mem_pathComponentIn_self (sub hu)) pathComponentIn_subset
  exact ⟨cu.antisymm (pc.isConnected.2.subset_connectedComponentIn hu sub),
    (pu.trans cu).antisymm (pc.subset_pathComponentIn hu sub)⟩

/-- **Above a deleted coordinate level, connected and path components are the whole upper side.**
In any product of real lines, remove the level set $z_k=a$ of one fixed coordinate. For a
marked point above that level, its connected component and its path component in the surviving
space are both exactly the tuples whose $k$th coordinate is greater than $a$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem upper_side {ι : Type*} (k : ι) (a : ℝ) (x : ι → ℝ) (hx : a < x k) :
    connectedComponentIn {z : ι → ℝ | z k ≠ a} x = {z | a < z k} ∧
    pathComponentIn {z : ι → ℝ | z k ≠ a} x = {z | a < z k} := by
  classical
  let A := update (fun _ : ι => (univ : Set ℝ)) k {a}
  have domain : (univ.pi A)ᶜ = {z : ι → ℝ | z k ≠ a} := by
    rw [univ_pi_update_univ]; rfl
  have read (C : ι → Set ℝ) (S : Set ℝ) (hc : ∀ i, C i = univ) (eq : S = Ioi a) :
      univ.pi (update C k S) = {z : ι → ℝ | a < z k} := by
    rw [funext hc, eq, univ_pi_update_univ]; rfl
  rw [← domain, component_one A x k (fun j h => by simp [A, update_of_ne h]),
    path_one A x k (fun j h => by simp [A, update_of_ne h])]
  rw [show A k = {a} by simp [A]]
  exact ⟨read _ _ (fun i => PreconnectedSpace.connectedComponent_eq_univ _) (line_side _ _ hx).1,
    read _ _ (fun i => eq_univ_iff_forall.mpr fun y => PathConnectedSpace.joined (x i) y)
      (line_side _ _ hx).2⟩

end Topology.RectangularDeletion
