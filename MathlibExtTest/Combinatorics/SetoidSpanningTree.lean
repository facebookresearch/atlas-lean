/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetoidSpanningTree
import Mathlib.Tactic.FinCases

/-!
# Tests for Kruskal's construction over a base partition

On the triangle with vertices `0, 1, 2` and edges `e₀ = 01`, `e₁ = 12`, `e₂ = 02`, taken in
this order over the discrete base partition, Kruskal's construction keeps `e₀` and `e₁` and drops
`e₂`, whose endpoints are already joined. Over the base partition that already joins `0` and `1`,
it drops `e₀` instead.
-/

namespace MathlibExtTest.SetoidSpanningTree

open MetaMathlibExt.SetoidSpanningTree

/-- The first endpoints of the triangle's edges `01`, `12`, `02`. -/
def a (e : Fin 3) : Fin 3 := if e = 1 then 1 else 0

/-- The second endpoints of the triangle's edges `01`, `12`, `02`. -/
def b (e : Fin 3) : Fin 3 := if e = 0 then 1 else 2

/-- The partition `{0, 1}, {2}`. -/
def pair01 : Setoid (Fin 3) := Setoid.ker fun x => decide (x = 2)

theorem not_R_01 (S : Finset (Fin 3)) (hS : ∀ e ∈ S, e ≠ 1 ∧ e ≠ 2) (x : Fin 3) :
    ¬ R ⊥ a b S x 2 ∨ x = 2 := by
  by_cases hx : x = 2
  · exact Or.inr hx
  · refine Or.inl fun h => hx ?_
    have h' := R_le (Q := pair01) (fun x y hxy => by rw [hxy]) (fun e he => ?_) h
    · have : decide (x = 2) = decide ((2 : Fin 3) = 2) := h'
      simpa using this
    · obtain ⟨h1, h2⟩ := hS e he
      show decide (a e = 2) = decide (b e = 2)
      fin_cases e <;> simp_all [a, b]

example : kruskalSet ⊥ a b (insert 2 (insert 1 {0})) = {0, 1} := by
  rw [kruskalSet_insert_max (by decide), kruskalSet_insert_max (by decide),
    show ({0} : Finset (Fin 3)) = insert 0 ∅ from rfl, kruskalSet_insert_max (by decide),
    kruskalSet_empty]
  have h0 : ¬ R ⊥ a b ∅ (a 0) (b 0) := by
    rw [R_empty_iff]
    show ¬ a 0 = b 0
    decide
  have h1 : ¬ R ⊥ a b (insert 0 ∅) (a 1) (b 1) := fun h =>
    ((not_R_01 _ (by decide) 1).resolve_right (by decide)) h
  have h2 : R ⊥ a b (insert 1 (insert 0 ∅)) (a 2) (b 2) := by
    have h01 : R ⊥ a b (insert 1 (insert 0 ∅)) (a 0) (b 0) := R_of_mem (by decide)
    have h12 : R ⊥ a b (insert 1 (insert 0 ∅)) (a 1) (b 1) := R_of_mem (by decide)
    exact Setoid.trans' _ h01 h12
  simp only [h0, h1, h2, ite_true, ite_false]
  decide

example : kruskalSet pair01 a b (insert 0 ∅) = ∅ := by
  rw [kruskalSet_insert_max (by decide), kruskalSet_empty]
  have h : R pair01 a b ∅ (a 0) (b 0) := by
    rw [R_empty_iff]
    show decide (a 0 = 2) = decide (b 0 = 2)
    decide
  simp only [h, ite_true]

end MathlibExtTest.SetoidSpanningTree
