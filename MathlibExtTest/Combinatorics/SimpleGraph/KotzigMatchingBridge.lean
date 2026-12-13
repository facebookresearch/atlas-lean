/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.KotzigMatchingBridge

open SimpleGraph SimpleGraph.MatchingBridge Finset

-- Two triangles on 0,1,2 and 3,4,5; their only crossing edge is 2--3.
private abbrev rel (u v : Fin 6) := u ≠ v ∧
  ((u.val < 3 ↔ v.val < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
private def bar : SimpleGraph (Fin 6) where
  Adj := rel
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
private instance : DecidableRel bar.Adj := fun u v => inferInstanceAs (Decidable (rel u v))
private def certificate : List (Fin 6 × Fin 6 × Finset (Fin 6)) :=
  [(2, 3, {0, 1, 2}), (0, 1, {0}), (4, 5, {4})]
private theorem accepted : accepts bar univ certificate = true := by decide +kernel
example : ∃! M : bar.Subgraph, M.IsPerfectMatching := (accepts_iff bar).mp ⟨_, accepted⟩
example {M : bar.Subgraph} (p : M.IsPerfectMatching) : M.Adj 2 3 ∧ M.Adj 0 1 ∧ M.Adj 4 5 := by
  have h := (matching_of_certificate bar accepted p).2
  rw [h, h, h]; decide +kernel
-- The last two matching edges were not bridges in the two original triangles.
example : ∀ v, 2 ≤ bar.degree v := by decide +kernel
example : ¬bar.IsBridge s((0 : Fin 6), 1) := by
  rw [isBridge_iff]; intro no; apply no
  let H := bar.deleteEdges {s((0 : Fin 6), 1)}
  have a : H.Adj 0 2 := deleteEdges_adj.mpr ⟨by decide +kernel, by decide +kernel⟩
  have b : H.Adj 2 1 := deleteEdges_adj.mpr ⟨by decide +kernel, by decide +kernel⟩
  exact a.reachable.trans b.reachable
example : cutCheck bar univ (0, 1, {0}) = false := by decide +kernel
example : cutCheck bar (rest univ 2 3) (0, 1, {0}) = true := by decide +kernel
example : accepts bar univ [(2, 3, {0, 1, 2})] = false := by decide +kernel
example : (solve bar [0, 1, 2, 3, 4, 5]).isSome = true := by decide +kernel

-- The square has two perfect matchings. Every proposed first cut fails.
private def square : SimpleGraph (Fin 4) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => fun h => h rfl⟩
private instance : DecidableRel square.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))
example : solve square [0, 1, 2, 3] = none := by decide +kernel
example : ¬∃! M : square.Subgraph, M.IsPerfectMatching := by
  rw [← solve_iff square [0, 1, 2, 3] (by decide +kernel)]
  rw [show solve square [0, 1, 2, 3] = none by decide +kernel]; simp

-- In P₄ the middle edge is a bridge but is NOT forced. Its proposed side has
-- cardinality two; accepting this step would be an unsound uniqueness certificate.
private def path : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩
private instance : DecidableRel path.Adj := fun u v => inferInstanceAs
  (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))
example : cutCheck path univ (1, 2, {0, 1}) = false := by decide +kernel
example : accepts (⊥ : SimpleGraph (Fin 0)) univ [] = true := by decide +kernel
