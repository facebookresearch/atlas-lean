/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CircularSplitModuli
import Mathlib.Tactic.NormNum

/-! Regression checks for three and four taxa, internal splits, and twists. -/

namespace DomainsTest.Biology.Phylogenetics.CircularSplitNetworks

open Domains.Biology.Phylogenetics.CircularSplitNetworks
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

example : Nat.card (InternalSplit 3) = 3 := by
  rw [card_internalSplit 3 (by decide)]
  norm_num [splitCount]

example : Nat.card (edges 3) = 3 := by
  rw [card_link_edges 3 (by decide)]
  decide

example : link 2 = ∅ := cone_three_and_link_empty.2

private def s : InternalSplit 3 := ⟨{1, 2}, by unfold IsThick; decide⟩
private def t : InternalSplit 3 := ⟨{1, 3}, by unfold IsThick; decide⟩

example : ({s, t} : Finset (InternalSplit 3)) ∈ edges 3 :=
  pair_splits_circular s t (by decide)

example : window (Equiv.refl (Fin 4)) 1 2 = {1, 2} := by decide

private def u : InternalSplit 3 := ⟨{2, 3}, by unfold IsThick; decide⟩

private def quad : CircularOrder 3 := Equiv.refl (Fin 4)

private theorem quad_chamber : chamber quad = {s, u} := by
  have check : ∀ A : Finset (Fin 4), 0 ∉ A ∧ 2 ≤ A.card ∧ A.card + 2 ≤ 4 →
      ((∃ i j : Fin 4, A = window quad i j ∨ A = (window quad i j)ᶜ) ↔
        A = {1, 2} ∨ A = {2, 3}) := by decide
  ext d
  rw [mem_chamber]
  rcases d with ⟨A, hA⟩
  change 0 ∉ A ∧ 2 ≤ A.card ∧ A.card + 2 ≤ 4 at hA
  simp only [Displays, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  exact check A hA

private theorem quad_singleton_face (d : InternalSplit 3) (hd : d ∈ chamber quad) :
    IsAssociahedralFace quad {d} := by
  refine ⟨Finset.singleton_subset_iff.mpr hd, ?_⟩
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  exact Or.inr (Or.inl (Finset.disjoint_left.mpr fun _ hx hy => Finset.mem_compl.mp hy hx))

private theorem quad_refinements (F : Finset (InternalSplit 3)) :
    refinements quad F = ({{s}, {u}} : Finset (Finset (InternalSplit 3))).filter (F ⊆ ·) := by
  classical
  have hT : (chamber quad).powersetCard (3 - 2) = {{s}, {u}} := by
    rw [quad_chamber, show 3 - 2 = 1 by decide, Finset.powersetCard_one]
    simp
  ext T
  unfold refinements
  rw [hT]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hT, hF, _⟩
    exact ⟨hT, hF⟩
  · rintro ⟨hT, hF⟩
    refine ⟨hT, hF, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact quad_singleton_face s (by rw [quad_chamber]; simp)
    · exact quad_singleton_face u (by rw [quad_chamber]; simp)

example : faceBarycenter quad ∅ s = 1 / 2 ∧ faceBarycenter quad ∅ u = 1 / 2 := by
  classical
  have hsu : s ≠ u := by decide
  have hsingle : ({s} : Finset (InternalSplit 3)) ≠ {u} :=
    fun h => hsu (Finset.singleton_injective h)
  constructor <;> norm_num [faceBarycenter, quad_refinements, Finset.filter_insert,
    Finset.filter_singleton, hsu, hsu.symm, hsingle]

example : faceBarycenter quad {s} s = 1 := by
  classical
  have hsu : s ≠ u := by decide
  norm_num [faceBarycenter, quad_refinements, Finset.filter_insert,
    Finset.filter_singleton, Finset.singleton_subset_iff, hsu]

example : reflectWindow (1 : Fin 4) 2 1 = 2 := by decide

example : reflectWindow (1 : Fin 4) 2 0 = 0 := by decide

end DomainsTest.Biology.Phylogenetics.CircularSplitNetworks
