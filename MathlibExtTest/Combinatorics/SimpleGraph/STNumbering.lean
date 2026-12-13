/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.STNumbering
import Mathlib.Data.List.Permutation
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph SimpleGraph.STOrder

-- Two incomparable middle vertices, plus the prescribed pole edge 0–3.
private def arc (x y : Fin 4) := (x = 0 ∧ y ≠ 0) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)
private instance : DecidableRel arc := fun x y => inferInstanceAs
  (Decidable ((x = 0 ∧ y ≠ 0) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)))
private abbrev diamond := fromRel arc
private instance : DecidableRel diamond.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (arc x y ∨ arc y x)))
private abbrev id4 : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := Equiv.refl _
private abbrev swap4 : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := Equiv.swap 1 2
private def all4 : List (Fin 4) := [0, 1, 2, 3]

example : check diamond 0 3 [0, 1, 2, 3] ∧ check diamond 0 3 [0, 2, 1, 3] ∧
    ¬check diamond 0 3 [0, 3, 1, 2] ∧ ¬check diamond 0 3 [0, 1, 1, 3] ∧
    ¬check diamond 3 0 all4 := by decide +kernel

private lemma idOrder : Numbering diamond 0 3 id4 := by
  unfold Numbering Witnesses; simp only [Set.mem_univ, true_implies]; decide +kernel

-- The two distinct topological orders give exactly the same bipolar orientation.
example : upward diamond swap4 = upward diamond id4 := by
  ext x y
  change (diamond.Adj x y ∧ swap4 x < swap4 y) ↔ (diamond.Adj x y ∧ id4 x < id4 y)
  fin_cases x <;> fin_cases y <;> decide +kernel
example : Bipolar diamond 0 3 (upward diamond id4) := bipolar_upward idOrder
example : diamond.IsVertexConnected 2 :=
  (numbering_iff (by decide) (by decide +kernel : diamond.Adj 0 3)).mp ⟨_, idOrder⟩
example : findOrder diamond 0 3 all4 = some all4 := by decide +kernel

-- A path admits a bipolar orientation between its ends even though it is not itself
-- two-vertex-connected. Choosing an adjacent internal pole instead must fail.
example : check (pathGraph 4) 0 3 all4 ∧ findOrder (pathGraph 4) 0 1 all4 = none := by
  decide +kernel
example : ¬(pathGraph 4).IsVertexConnected 2 := by
  intro conn
  have orders := exists_numbering conn (by decide +kernel : (pathGraph 4).Adj 0 1)
  obtain ⟨l, hit⟩ := (find_spec 0 1 all4 (by decide +kernel) (by decide +kernel)).mpr orders
  rw [show findOrder (pathGraph 4) 0 1 all4 = none by decide +kernel] at hit; contradiction
example : (pathGraph 4 ⊔ edge (0 : Fin 4) 3).IsVertexConnected 2 := by
  obtain ⟨q, h, _⟩ := (check_spec 0 3 all4).mp (by decide +kernel : check (pathGraph 4) 0 3 all4)
  exact (augmented_iff (by decide) (by decide : (0 : Fin 4) ≠ 3)).mp ⟨_, bipolar_upward h⟩
