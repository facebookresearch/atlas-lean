/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SoftRobinsonFoulds

/-! # Tests for soft Robinson–Foulds distance -/

@[expose] public section

open Finset Domains.Biology.Phylogenetics.SoftRobinsonFoulds
open scoped symmDiff

namespace DomainsTest.Biology.Phylogenetics.SoftRobinsonFoulds

-- Vertices 4, 5, 6 carry taxa 0, 1, 2. The parents of 3 can be {1}, {1,2}, or {0,1,2}.
private def parents (mode : Fin 4) (v : Fin 7) : Finset (Fin 7) :=
  match v.val with
  | 0 => ∅
  | 1 | 2 => {0}
  | 3 => if mode = 0 then {1} else if mode = 1 then {1, 2} else {0, 1, 2}
  | 4 => {1}
  | 5 => if mode = 3 then {1} else {2}
  | _ => {3}

private def network (mode : Fin 4) : ClusterNetwork (Fin 3) (Fin 7) where
  parents := parents mode
  root := 0
  source_iff := by revert mode; decide
  acyclic := by
    have step : ∀ u v : Fin 7, u ∈ parents mode v → u < v := by revert mode; decide
    have forward {u v : Fin 7} (h : Relation.TransGen (fun a b ↦ a ∈ parents mode b) u v) :
        u < v := by
      induction h with
      | single he => exact step _ _ he
      | tail _ he ih => exact lt_trans ih (step _ _ he)
    exact fun v h ↦ (lt_irrefl v) (forward h)
  label := {
    toFun := fun x ↦ ⟨⟨x.val + 4, by omega⟩, by revert mode x; decide⟩
    invFun := fun v ↦ ⟨v.val.val - 4, by omega⟩
    left_inv := by revert mode; decide
    right_inv := by revert mode; decide }
  reticulation_child := by revert mode; decide

-- The extra choice of parent creates exactly one new two-taxon cluster, not a new copy of
-- every singleton. The root cluster and the empty cluster are excluded by the same equality.
example : (network 1).softClusters =
    ({{0}, {1}, {2}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
  decide

example : (network 0).hardClusters = ({{0}, {1}, {2}, {0, 2}} : Finset (Finset (Fin 3))) := by
  decide

example : softRF (network 0) (network 1) = 1 / 2 := by
  have h : ((network 0).softClusters ∆ (network 1).softClusters).card = 1 := by
    rw [Finset.symmDiff_def]
    decide
  rw [softRF, h, Nat.cast_one]

-- A third possible parent at 3 gives a nonbinary star, not an additional binary tree.
example : (network 2).displayingSwitchings.card = 2 := by decide

-- The networks are not even isomorphic: only the second has a vertex with three parents.
example : (∀ v, ((network 1).parents v).card ≤ 2) ∧
    ((network 2).parents 3).card = 3 ∧ softRF (network 1) (network 2) = 0 :=
  ⟨by decide, by decide, (softRF_eq_zero_iff _ _).2 (by decide)⟩

-- Now both taxa 0 and 1 sit below vertex 1. Choosing the root as the parent of 3 leaves
-- vertex 2 unlabelled and childless. Removing it restores binary branching at the root.
example : (network 3).displayingSwitchings.card = 2 := by decide

-- The pair {0,1} appears after switching even though it is not a hard cluster.
example : {0, 1} ∈ (network 3).softClusters ∧ {0, 1} ∉ (network 3).hardClusters := by decide

example : hardRF (network 1) (network 3) = 1 := by
  have h : ((network 1).hardClusters ∆ (network 3).hardClusters).card = 2 := by
    rw [Finset.symmDiff_def]
    decide
  simp [hardRF, h]

private def oneVertex : ClusterNetwork Unit Unit where
  parents _ := ∅
  root := ()
  source_iff := by decide
  acyclic := by
    intro v h
    obtain ⟨u, _, huv⟩ := Relation.TransGen.tail'_iff.mp h
    exact Finset.notMem_empty u huv
  label := {
    toFun := fun x ↦ ⟨x, by simp⟩
    invFun := Subtype.val
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  reticulation_child := by decide

-- There is one way to choose parents, but its root has no surviving children.
-- Checking the displayed switchings rather than the soft clusters distinguishes this case.
example : Fintype.card oneVertex.Switching = 1 ∧ oneVertex.displayingSwitchings = ∅ := by decide

end DomainsTest.Biology.Phylogenetics.SoftRobinsonFoulds
