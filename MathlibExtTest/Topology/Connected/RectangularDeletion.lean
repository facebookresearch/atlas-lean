/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.RectangularDeletion.Binary
import MathlibExt.Topology.Connected.RectangularDeletion.Detection
import MathlibExt.Topology.Connected.RectangularDeletion.Levels
import MathlibExt.Topology.Connected.RectangularDeletion.Sharp
import Counterexamples.TopologistsSineCurve
import Mathlib.Tactic

/-!
# Binary, infinite-product and degenerate rectangular deletions
-/

noncomputable section
open Set Function Topology.RectangularDeletion
namespace RectangularDeletionTest

-- A dense, nonclosed rectangle: delete all pairs whose two entries are irrational.
example : IsPathConnected (({x : ℝ | Irrational x} ×ˢ {x : ℝ | Irrational x})ᶜ) := by
  have h : {x : ℝ | Irrational x} ⊂ univ := ssubset_univ_iff_nonempty_compl.mpr ⟨0, by simp⟩
  exact binary_path h h
example (A B : Set ℝ) (ha : A ≠ univ) (hb : B ≠ univ) : IsConnected (A ×ˢ B)ᶜ :=
  binary (ssubset_univ_iff.mpr ha) (ssubset_univ_iff.mpr hb)
example (a b : ℝ) : IsPathConnected ((({a} : Set ℝ) ×ˢ {b})ᶜ) :=
  binary_path (ssubset_univ_iff_nonempty_compl.mpr ⟨a + 1, by simp⟩)
    (ssubset_univ_iff_nonempty_compl.mpr ⟨b + 1, by simp⟩)

-- Connected need not mean path-connected even when the deleted rectangle is proper in both factors.
example {A : Set TopologistsSineCurve.T} (hA : A ⊂ univ) (B : Set ℝ) (hB : B ⊂ univ) :
    IsConnected (A ×ˢ B)ᶜ ∧ ¬ IsPathConnected (A ×ˢ B)ᶜ := by
  let : ConnectedSpace TopologistsSineCurve.T := isConnected_iff_connectedSpace.mp
    TopologistsSineCurve.isConnected_T
  exact ⟨binary hA hB, fun h => TopologistsSineCurve.not_isPathConnected_T
    (isPathConnected_iff_pathConnectedSpace.mpr (((binary_iff hA hB).2.mp h).1))⟩
example {ι : Type*} [IsEmpty ι] (x : ι → ℝ) :
    connectedComponentIn (univ.pi (fun _ : ι => ({0} : Set ℝ)))ᶜ x = ∅ :=
  connectedComponentIn_eq_empty fun h => h (fun i => isEmptyElim i)
example {ι : Type*} (A : ι → Set ℝ) (x : ι → ℝ) (hx : x ∈ univ.pi A) :
    pathComponentIn (univ.pi A)ᶜ x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hy.source_mem hx

example {k : ℕ} {a : ℝ} (x : ℕ → ℝ) (hx : a < x k) :
    pathComponentIn {z : ℕ → ℝ | z k ≠ a} x = {z | a < z k} := (upper_side k a x hx).2
example (x : Bool → ℝ) (hx : 0 < x false) (y : Bool → ℝ) (hy : y false < 0) :
    y ∉ connectedComponentIn {z : Bool → ℝ | z false ≠ 0} x := by
  rw [(upper_side false 0 x hx).1]; exact hy.not_gt
example (x : ℕ → ℝ) (out : x 0 ≠ 0) :
    connectedComponentIn (univ.pi (fun _ : ℕ => ({0} : Set ℝ)))ᶜ x =
      (univ.pi (fun _ : ℕ => ({0} : Set ℝ)))ᶜ := by
  have h := component_two (fun _ : ℕ => ({0} : Set ℝ)) x ((outside_iff _).mpr ⟨0, out⟩) (by
    refine ⟨0, ⟨1, ?_, by simp⟩, 1, ⟨1, ?_, by simp⟩, by decide⟩ <;> simp)
  simpa [← compl_eq_univ_sdiff] using h
example (p : ℕ → ℝ) (q : ℕ → ℝ) (hp : p 3 ≠ 0) (hq : q 5 ≠ 0) :
    JoinedIn (univ.pi (fun _ : ℕ => ({0} : Set ℝ)))ᶜ p q := by
  apply (same_path _ _ _ ((outside_iff _).mpr ⟨3, hp⟩)).mpr
  refine ⟨fun i _ => PathConnectedSpace.joined .., (outside_iff _).mpr ⟨5, hq⟩, ?_⟩
  intro k only; let j := k + 1
  have e : j ≠ k := by dsimp [j]; omega
  exact ((show (1 : ℝ) ≠ 0 by norm_num) (only j e (PathConnectedSpace.joined _ 1))).elim

example (A : ℕ → Set ℝ) (d : ∃ i ∈ active (fun _ => (univ : Set ℝ)) A,
    ∃ j ∈ active (fun _ => (univ : Set ℝ)) A, i ≠ j) :
    IsPathConnected (univ.pi A)ᶜ := by
  simpa [← compl_eq_univ_sdiff] using path_connected (fun _ : ℕ => isPathConnected_univ (X := ℝ)) d
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
    (hX : ¬ ConnectedSpace X) (A : Set X) (B : Set Y) (hx : x ∉ A) (hy : y ∉ B) :
    ¬ IsConnected (A ×ˢ B)ᶜ := by
  intro h; apply hX
  have d := binary_iff (ssubset_univ_iff_nonempty_compl.mpr ⟨x, hx⟩)
    (ssubset_univ_iff_nonempty_compl.mpr ⟨y, hy⟩)
  exact (d.1.mp h).1
example {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (C A : ∀ i, Set (X i))
    (d : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j) (k : ι) (empty : C k = ∅) :
    ¬ IsPathConnected (univ.pi C \ univ.pi A) := by
  intro h; have ne := ((factor_iff d).2.mp h k).nonempty
  rw [empty] at ne; exact not_nonempty_empty ne
example {ι : Type*} (k : ι) (x : ι → ℝ) (a : ℝ) (hx : a < x k) :
    connectedComponentIn {z : ι → ℝ | z k ≠ a} x = pathComponentIn {z : ι → ℝ | z k ≠ a} x :=
  (upper_side k a x hx).1.trans (upper_side k a x hx).2.symm

end RectangularDeletionTest
