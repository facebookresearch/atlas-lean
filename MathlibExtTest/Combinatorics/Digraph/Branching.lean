/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.Branching

/-!
# Tests for branchings of a digraph

The examples check the directed path `0 → 1 → 2` (a branching of the complete digraph, in which
`1` and `2`, both reachable from `0`, are comparable for reachability), the fork `0 → 1`, `0 → 2`
(two arcs leaving `0`: no branching, and `1`, `2` are both reachable from `0` but not from each
other), a digraph whose arcs are not arcs of `D`, and the empty branching.
-/

@[expose] public section

open Digraph Relation

namespace MathlibExtTest.Combinatorics.Branching

/-- The directed path `0 → 1 → 2`. -/
def path3 : Digraph (Fin 3) where
  Adj i j := i.val + 1 = j.val

/-- The fork `0 → 1`, `0 → 2`. -/
def fork3 : Digraph (Fin 3) where
  Adj i j := i = 0 ∧ j ≠ 0

/-- The path is a branching of the complete digraph (positive instance). -/
theorem path3_isBranching : (⊤ : Digraph (Fin 3)).IsBranching path3 := by
  refine ⟨fun _ _ _ => trivial, fun u v w huv huw => ?_⟩
  simp only [path3] at huv huw
  exact Fin.ext (by omega)

/-- The fork has two arcs leaving `0`, so it is not a branching (negative instance). -/
example : ¬ (⊤ : Digraph (Fin 3)).IsBranching fork3 := by
  intro h
  have : (1 : Fin 3) = 2 := h.2 (u := 0) (v := 1) (w := 2) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩
  exact absurd this (by decide)

/-- The arcs of a branching are arcs of the digraph: the path is no branching of the digraph
with no arcs (negative instance). -/
example : ¬ (⊥ : Digraph (Fin 3)).IsBranching path3 := by
  intro h
  exact h.le (v := 0) (w := 1) rfl

/-- The digraph with no arcs is a branching of the path. -/
example : path3.IsBranching ⊥ := isBranching_bot path3

/-- In the path, `1` and `2` are reachable from `0`, so they are comparable for reachability:
the arcs of a branching are right-unique (`IsBranching.rightUnique`), so Mathlib's
`Relation.ReflTransGen.total_of_right_unique` applies. -/
example : ReflTransGen path3.Adj 1 2 ∨ ReflTransGen path3.Adj 2 1 := by
  have h01 : path3.Adj 0 1 := rfl
  have h12 : path3.Adj 1 2 := rfl
  exact ReflTransGen.total_of_right_unique path3_isBranching.rightUnique
    (ReflTransGen.single h01) ((ReflTransGen.single h01).tail h12)

/-- In the fork, `1` and `2` are both reachable from `0` but neither reaches the other: the
comparability above needs at most one arc leaving each vertex, the right-uniqueness that
`Relation.ReflTransGen.total_of_right_unique` assumes. -/
example : ReflTransGen fork3.Adj 0 1 ∧ ReflTransGen fork3.Adj 0 2 ∧
    ¬ ReflTransGen fork3.Adj 1 2 ∧ ¬ ReflTransGen fork3.Adj 2 1 := by
  have hstuck : ∀ {a b : Fin 3}, a ≠ 0 → ReflTransGen fork3.Adj a b → b = a := by
    intro a b ha h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨hb, -⟩ := hbc
      subst hb
      exact absurd ih.symm ha
  refine ⟨ReflTransGen.single ⟨rfl, by decide⟩, ReflTransGen.single ⟨rfl, by decide⟩,
    fun h => absurd (hstuck (by decide) h) (by decide),
    fun h => absurd (hstuck (by decide) h) (by decide)⟩

end MathlibExtTest.Combinatorics.Branching
