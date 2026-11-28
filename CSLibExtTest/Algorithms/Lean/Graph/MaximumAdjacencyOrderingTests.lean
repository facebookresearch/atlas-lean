/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MaximumAdjacencyOrdering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for maximum adjacency orderings -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MaxNTimesCoverage (IsSubmodular)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity)

-- The path 1 -- 0 -- 2 has weights 3 and 1, respectively.
private def pathWeight (u v : Fin 3) : ℝ :=
  if u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 then 3
  else if u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0 then 1 else 0

-- At step 1 of (0, 1, 2), the heavier edge goes to vertex 1.
example :
    let P := univ.filter (· < (1 : Fin 3))
    ((∑ v ∈ P, pathWeight 1 v) = 3) ∧ ((∑ v ∈ P, pathWeight 2 v) = 1) := by
  dsimp only
  rw [show univ.filter (· < (1 : Fin 3)) = {0} by decide]
  norm_num [pathWeight]

private theorem path_cut_scores :
    cutCapacity pathWeight {0, 1} - cutCapacity pathWeight {1} = -2 ∧
    cutCapacity pathWeight {0, 2} - cutCapacity pathWeight {2} = 2 := by
  have c01 : (univ : Finset (Fin 3)) \ {0, 1} = {2} := by decide
  have c1 : (univ : Finset (Fin 3)) \ {1} = {0, 2} := by decide
  have c02 : (univ : Finset (Fin 3)) \ {0, 2} = {1} := by decide
  have c2 : (univ : Finset (Fin 3)) \ {2} = {0, 1} := by decide
  norm_num [cutCapacity, c01, c1, c02, c2, sum_insert, pathWeight]

-- The swapped order (0, 2, 1) has the same first vertex but fails the score comparison.
example : ¬ IsMaximumAdjacencyOrdering (cutCapacity pathWeight)
    (Equiv.swap (1 : Fin 3) 2) (2, 1) := by
  intro h
  have hs := h.2.2.2 (1 : Fin 3) 2 (by decide)
  have hp : (univ.filter (· < (1 : Fin 3))).image (Equiv.swap (1 : Fin 3) 2) = {0} := by decide
  change cutCapacity pathWeight (insert _ _) - cutCapacity pathWeight {_} ≤
    cutCapacity pathWeight (insert _ _) - cutCapacity pathWeight {_} at hs
  rw [hp, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
    show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide] at hs
  have h20 : ({2, 0} : Finset (Fin 3)) = {0, 2} := by decide
  have h10 : ({1, 0} : Finset (Fin 3)) = {0, 1} := by decide
  rw [h20, h10, path_cut_scores.1, path_cut_scores.2] at hs
  norm_num at hs

-- With every score tied, both orders are permitted. Their designated pairs differ.
example : IsMaximumAdjacencyOrdering (fun _ => 0) (Equiv.refl (Fin 3)) (1, 2) ∧
    IsMaximumAdjacencyOrdering (fun _ => 0) (Equiv.swap (1 : Fin 3) 2) (2, 1) := by
  constructor <;> refine ⟨fun _ => rfl, ?_, by decide, ?_⟩
  all_goals simp [IsSubmodular]

example : ¬ IsMaximumAdjacencyOrdering (fun _ => 0) (Equiv.refl (Fin 3)) (2, 1) := by
  intro h
  have hpair : ((2, 1) : Fin 3 × Fin 3) = (1, 2) := h.2.2.1
  exact (by decide : ((2, 1) : Fin 3 × Fin 3) ≠ (1, 2)) hpair

-- With two vertices and a symmetric submodular function, the only non-self comparison
-- is at the empty prefix. The first vertex is also the penultimate vertex.
example (f : Finset (Fin 2) → ℝ) (hs : ∀ S, f S = f (univ \ S)) (hf : IsSubmodular f) :
    IsMaximumAdjacencyOrdering f (Equiv.refl (Fin 2)) (0, 1) := by
  refine ⟨hs, hf, by decide, ?_⟩
  intro i j hij
  obtain rfl | hij := eq_or_lt_of_le hij
  · exact le_rfl
  have hi := (by decide : ∀ i j : Fin 2, i < j → i = 0) i j hij
  have hj := (by decide : ∀ i j : Fin 2, i < j → j = 1) i j hij
  subst i j
  have hp : (univ.filter (· < (0 : Fin 2))).image (Equiv.refl (Fin 2)) = ∅ := by decide
  change f (insert _ _) - f {_} ≤ f (insert _ _) - f {_}
  simp only [hp, insert_empty, sub_self, le_refl]

-- Even on two vertices, the set function must be symmetric.
example : ¬ IsMaximumAdjacencyOrdering
    (fun S : Finset (Fin 2) => if 0 ∈ S then 1 else 0) (Equiv.refl (Fin 2)) (0, 1) := by
  intro h
  have hsym := h.1 ∅
  norm_num at hsym

-- Giving value -1 only to singletons violates diminishing returns.
example : ¬ IsMaximumAdjacencyOrdering
    (fun S : Finset (Fin 2) => if S.card = 1 then -1 else 0) (Equiv.refl (Fin 2)) (0, 1) := by
  intro h
  have hsub := h.2.1 ∅ {0} 1 (empty_subset _) (by decide)
  norm_num [card_insert_of_notMem (show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide)] at hsub

-- Public API client: the graph characterization accepts the identity order on the path.
example : IsMaximumAdjacencyOrdering (cutCapacity pathWeight) (Equiv.refl (Fin 3)) (1, 2) := by
  have hsym (u v : Fin 3) : pathWeight u v = pathWeight v u := by
    fin_cases u <;> fin_cases v <;> norm_num [pathWeight]
  have hw (u v : Fin 3) : 0 ≤ pathWeight u v := by
    unfold pathWeight
    split_ifs <;> norm_num
  apply (isMaximumAdjacencyOrdering_cutCapacity_iff hsym hw _ _).mpr
  refine ⟨by decide, ?_⟩
  intro i j hij
  obtain rfl | hij := eq_or_lt_of_le hij
  · exact le_rfl
  have hi := (by decide : ∀ i j : Fin 3, i < j → i = 0 ∨ i = 1) i j hij
  rcases hi with rfl | rfl
  · have hp : (univ.filter (· < (0 : Fin 3))).image (Equiv.refl (Fin 3)) = ∅ := by decide
    change (∑ v ∈ _, pathWeight _ v) ≤ ∑ v ∈ _, pathWeight _ v
    simp only [hp, sum_empty, le_refl]
  · have hj := (by decide : ∀ j : Fin 3, 1 < j → j = 2) j hij
    subst j
    have hp : (univ.filter (· < (1 : Fin 3))).image (Equiv.refl (Fin 3)) = {0} := by decide
    change (∑ v ∈ _, pathWeight _ v) ≤ ∑ v ∈ _, pathWeight _ v
    rw [hp]
    norm_num [pathWeight]

end Cslib.Algorithms.Lean.Graph
