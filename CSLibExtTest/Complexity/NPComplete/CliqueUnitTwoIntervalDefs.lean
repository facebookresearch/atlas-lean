/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition (IsUnitTwoIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueUnitTwoIntervalInstance) :
    cliqueUnitTwoIntervalDec (bitEncode i) = true ↔
      WellFormed i ∧ CliqueUnitTwoIntervalFeasible i := by
  simp [cliqueUnitTwoIntervalDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev edge (K : ℕ) : CliqueUnitTwoIntervalInstance := (2, [(0, 1)], K)

/-- Two vertices without an edge; bound `K`. -/
private abbrev noEdge (K : ℕ) : CliqueUnitTwoIntervalInstance := (2, [], K)

/-- Vertex `v` gets the unit intervals starting at `c v` and `10 + c v`. -/
private abbrev starts (c : ℝ) (v : Fin 2) (j : Fin 2) : ℝ := 10 * (j : ℝ) + c * (v : ℝ)

/-- The two intervals of a vertex, `10` apart, are disjoint. -/
private theorem starts_disjoint (c : ℝ) (v : Fin 2) :
    Set.Icc (starts c v 0) (starts c v 0 + 1) ∩ Set.Icc (starts c v 1) (starts c v 1 + 1) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and,
    starts, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  intro _ h1 h2
  linarith

/-- The edge is a unit 2-interval graph: `[0, 1]` and `[1, 2]` touch. -/
private theorem edge_unit (K : ℕ) : IsUnitTwoIntervalGraph (Graph (edge K)) := by
  refine ⟨starts 1, starts_disjoint 1, fun u v huv => iff_of_true ?_ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  · refine ⟨1, Set.mem_iUnion.2 ⟨0, ?_⟩, Set.mem_iUnion.2 ⟨0, ?_⟩⟩ <;>
      fin_cases u <;> fin_cases v <;> simp_all [starts]

/-- The edgeless pair is a unit 2-interval graph: vertex `1`'s intervals sit `3` to the right
of vertex `0`'s. -/
private theorem noEdge_unit (K : ℕ) : IsUnitTwoIntervalGraph (Graph (noEdge K)) := by
  refine ⟨starts 3, starts_disjoint 3, fun u v huv =>
    iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_⟩
  rintro ⟨x, hx, hy⟩
  simp only [Set.mem_iUnion, Set.mem_Icc, starts] at hx hy
  obtain ⟨j, hj⟩ := hx
  obtain ⟨k, hk⟩ := hy
  fin_cases u <;> fin_cases v <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

/-- The edge has a clique of size `2`, itself. -/
private theorem edge_feasible : CliqueUnitTwoIntervalFeasible (edge 2) := by
  refine ⟨Finset.univ, by simp, fun u _ v _ huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A clique of size `2` in the edgeless pair would be both vertices, which are not adjacent. -/
private theorem noEdge_infeasible : ¬ CliqueUnitTwoIntervalFeasible (noEdge 2) := by
  rintro ⟨S, hS, hcl⟩
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (by
    simpa using Finset.card_le_univ S) (by simpa using hS))
  have h := hcl (show (0 : Fin 2) ∈ (S : Set (Fin 2)) by simp [huniv])
    (show (1 : Fin 2) ∈ (S : Set (Fin 2)) by simp [huniv]) (by decide)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem accepts the encoding of `edge 2`. -/
example : cliqueUnitTwoIntervalDec (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) := ⟨by dsimp only; decide, by decide, by decide, edge_unit 2⟩
  simp [cliqueUnitTwoIntervalDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `noEdge 2`. -/
example : WellFormed (noEdge 2) ∧ cliqueUnitTwoIntervalDec (bitEncode (noEdge 2)) = false :=
  ⟨⟨by dsimp only; decide, by decide, by decide, noEdge_unit 2⟩, by
    simp [cliqueUnitTwoIntervalDec, bitDecode_bitEncode, noEdge_infeasible]⟩

/-- A vertex's own two intervals must be disjoint: overlapping starts `0` and `1/2` fail. -/
example : (Set.Icc (0 : ℝ) (0 + 1) ∩ Set.Icc (1 / 2) (1 / 2 + 1)) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.1 ⟨1, by norm_num, by norm_num⟩

/-- Malformed: the bound `0`. The empty set is a clique of size `0`, so the feasibility
predicate alone accepts the instance; `WellFormed` rejects it. -/
example : CliqueUnitTwoIntervalFeasible (noEdge 0) ∧
    cliqueUnitTwoIntervalDec (bitEncode (noEdge 0)) = false := by
  have hw : ¬ WellFormed (noEdge 0) := fun h => absurd h.2.1 (by decide)
  exact ⟨⟨∅, by simp, by simp⟩, by simp [cliqueUnitTwoIntervalDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `3` exceeds the two vertices, and a self-loop. -/
example : ¬ WellFormed (edge 3) ∧
    ¬ WellFormed ((1, [(0, 0)], 1) : CliqueUnitTwoIntervalInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueUnitTwoIntervalDec [true] = false := by
  have h : bitDecode (α := CliqueUnitTwoIntervalInstance) [true] = none := rfl
  simp [cliqueUnitTwoIntervalDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
