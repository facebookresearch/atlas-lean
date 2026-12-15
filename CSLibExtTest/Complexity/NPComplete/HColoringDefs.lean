/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HColoringDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphHomomorphism (GraphHomomorphismFeasible GraphTarget)

/-- On a decoded instance the decision problem is well-formedness and feasibility of the GRAPH
HOMOMORPHISM instance into the pattern. -/
example (m : ℕ) (hs : List (ℕ × ℕ)) (i : HColoringInstance) :
    hColoringDec m hs (bitEncode i) = true ↔ GraphHomomorphism.WellFormed (withPattern m hs i) ∧
      GraphHomomorphismFeasible (withPattern m hs i) := by
  simp [hColoringDec, bitDecode_bitEncode]

/-- The GRAPH HOMOMORPHISM instance pairs the input graph with the pattern. -/
example : withPattern 3 [(0, 1), (1, 2), (0, 2)] ((2, [(0, 1)]) : HColoringInstance) = (2, [(0,
    1)], 3, [(0, 1), (1, 2), (0, 2)]) :=
  rfl

/-- Adjacency in the edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle `K_3` is a valid pattern: a simple edge list whose graph is not bipartite. -/
example : ValidPattern 3 [(0, 1), (1, 2), (0, 2)] := by
  refine ⟨by decide, ?_⟩
  rintro ⟨c⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have hadj : ∀ a b : Fin 3, a ≠ b → ((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] ∨
      ((b : ℕ), (a : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] := by decide
  exact c.valid ((edgeGraph_adj _ _ _ _).2 ⟨hab, hadj a b hab⟩) he

/-- The edge `K_2` is bipartite, so it is not a valid pattern. -/
example : ¬ ValidPattern 2 [(0, 1)] := fun h => h.2 ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩

/-- The GRAPH HOMOMORPHISM instance from the triangle to `K_3`. -/
private abbrev triK3 : GraphHomomorphism.GraphHomomorphismInstance := (3, [(0, 1), (1, 2), (0,
    2)], 3, [(0, 1), (1, 2), (0, 2)])

/-- With the pattern `K_3`, the triangle maps onto it by the identity: the decision problem
accepts. -/
example : hColoringDec 3 [(0, 1), (1, 2), (0, 2)] (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : HColoringInstance)) = true := by
  let : DecidableRel (GraphTarget triK3).Adj :=
      fun u v => decidable_of_iff _ (edgeGraph_adj _ _ u v).symm
  have hw : GraphHomomorphism.WellFormed (withPattern 3 [(0, 1), (1, 2), (0, 2)] ((3, [(0, 1), (1,
      2), (0, 2)]) : HColoringInstance)) := by
    show GraphHomomorphism.WellFormed triK3
    unfold GraphHomomorphism.WellFormed
    decide
  have hf : GraphHomomorphismFeasible (withPattern 3 [(0, 1), (1, 2), (0, 2)] ((3, [(0, 1), (1,
      2), (0, 2)]) : HColoringInstance)) := by
    show GraphHomomorphismFeasible triK3
    exact ⟨fun v => v, by decide⟩
  simp [hColoringDec, bitDecode_bitEncode, hw, hf]

/-- The GRAPH HOMOMORPHISM instance from `K_4` to `K_3`. -/
private abbrev k4K3 : GraphHomomorphism.GraphHomomorphismInstance := (4, [(0, 1), (0, 2), (0, 3),
    (1, 2), (1, 3), (2, 3)], 3, [(0, 1), (1, 2), (0, 2)])

/-- With the pattern `K_3`, `K_4` has no homomorphism (it is not 3-colorable): the decision problem
rejects it. -/
example : GraphHomomorphism.WellFormed (withPattern 3 [(0, 1), (1, 2), (0, 2)] ((4, [(0, 1), (0,
    2), (0, 3), (1, 2), (1, 3), (2, 3)]) : HColoringInstance)) ∧
    hColoringDec 3 [(0, 1), (1, 2), (0, 2)] (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1,
        3), (2, 3)]) : HColoringInstance)) = false := by
  let : DecidableRel (GraphTarget k4K3).Adj :=
      fun u v => decidable_of_iff _ (edgeGraph_adj _ _ u v).symm
  have hf : ¬ GraphHomomorphismFeasible (withPattern 3 [(0, 1), (1, 2), (0, 2)] ((4, [(0, 1), (0,
      2), (0, 3), (1, 2), (1, 3), (2, 3)]) : HColoringInstance)) := by
    show ¬ GraphHomomorphismFeasible k4K3
    unfold GraphHomomorphismFeasible
    decide
  refine ⟨?_, by simp [hColoringDec, bitDecode_bitEncode, hf]⟩
  show GraphHomomorphism.WellFormed k4K3
  unfold GraphHomomorphism.WellFormed
  decide

/-- The GRAPH HOMOMORPHISM instance from a doubly listed edge to `K_3`. -/
private abbrev dupK3 : GraphHomomorphism.GraphHomomorphismInstance := (2, [(0, 1), (0, 1)], 3,
    [(0, 1), (1, 2), (0, 2)])

/-- A repeated edge is malformed, though the edge maps onto `K_3`: the decision problem rejects
it. -/
example : GraphHomomorphismFeasible (withPattern 3 [(0, 1), (1, 2), (0, 2)] ((2, [(0, 1), (0,
    1)]) : HColoringInstance)) ∧
    hColoringDec 3 [(0, 1), (1, 2), (0, 2)] (bitEncode ((2, [(0, 1), (0,
        1)]) : HColoringInstance)) = false := by
  let : DecidableRel (GraphTarget dupK3).Adj :=
      fun u v => decidable_of_iff _ (edgeGraph_adj _ _ u v).symm
  have hw : ¬ GraphHomomorphism.WellFormed (withPattern 3 [(0, 1), (1, 2), (0, 2)] ((2, [(0, 1),
      (0, 1)]) : HColoringInstance)) := by
    show ¬ GraphHomomorphism.WellFormed dupK3
    unfold GraphHomomorphism.WellFormed
    decide
  refine ⟨?_, by simp [hColoringDec, bitDecode_bitEncode, hw]⟩
  show GraphHomomorphismFeasible dupK3
  exact ⟨![0, 1], by decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hColoringDec 3 [(0, 1), (1, 2), (0, 2)] [true] = false := by
  have h : bitDecode (α := HColoringInstance) [true] = none := rfl
  simp [hColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.HColoring
