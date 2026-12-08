/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK (IsMultipleIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueThreeIntervalInstance) :
    cliqueThreeIntervalDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueThreeIntervalFeasible i := by
  simp [cliqueThreeIntervalDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev edge (K : ℕ) : CliqueThreeIntervalInstance := (2, [(0, 1)], K)

/-- Two vertices without an edge; bound `K`. -/
private abbrev noEdge (K : ℕ) : CliqueThreeIntervalInstance := (2, [], K)

/-- The edge is a `3`-interval graph: all six intervals are the point `0`. -/
private theorem edge_three_interval (K : ℕ) : IsMultipleIntervalGraph 3 (Graph (edge K)) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun u v huv => iff_of_true ?_ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  · exact ⟨0, Set.mem_iUnion.2 ⟨0, by simp⟩, Set.mem_iUnion.2 ⟨0, by simp⟩⟩

/-- The edgeless pair is a `3`-interval graph: vertex `v` gets the point `10 v` three times. -/
private theorem noEdge_three_interval (K : ℕ) : IsMultipleIntervalGraph 3 (Graph (noEdge K)) := by
  refine ⟨fun v _ => 10 * (v : ℝ), fun v _ => 10 * (v : ℝ), fun _ _ => le_rfl,
    fun u v huv => iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_⟩
  rintro ⟨x, hx, hy⟩
  simp only [Set.mem_iUnion, Set.Icc_self, Set.mem_singleton_iff, exists_const] at hx hy
  have : (u : ℝ) = v := by linarith
  exact huv (Fin.ext (by exact_mod_cast this))

/-- The edge has a clique of size `2`, itself. -/
private theorem edge_feasible : CliqueThreeIntervalFeasible (edge 2) := by
  refine ⟨Finset.univ, by simp, fun u _ v _ huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A clique of size `2` in the edgeless pair would be both vertices, which are not adjacent. -/
private theorem noEdge_infeasible : ¬ CliqueThreeIntervalFeasible (noEdge 2) := by
  rintro ⟨S, hS, hcl⟩
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (by
    simpa using Finset.card_le_univ S) (by simpa using hS))
  have h := hcl (show (0 : Fin 2) ∈ (S : Set (Fin 2)) by simp [huniv])
    (show (1 : Fin 2) ∈ (S : Set (Fin 2)) by simp [huniv]) (by decide)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem accepts the encoding of `edge 2`. -/
example : cliqueThreeIntervalDec (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) :=
    ⟨by dsimp only; decide, by decide, by decide, edge_three_interval 2⟩
  simp [cliqueThreeIntervalDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `noEdge 2`. -/
example : WellFormed (noEdge 2) ∧ cliqueThreeIntervalDec (bitEncode (noEdge 2)) = false :=
  ⟨⟨by dsimp only; decide, by decide, by decide, noEdge_three_interval 2⟩, by
    simp [cliqueThreeIntervalDec, bitDecode_bitEncode, noEdge_infeasible]⟩

/-- Any one of a vertex's intervals can carry an adjacency: vertex `0` with intervals at `0`,
`5`, `9` meets vertex `1` with intervals at `2`, `4`, `9` only through the third. -/
example : ((⋃ j, Set.Icc ((![0, 5, 9] : Fin 3 → ℝ) j) ((![0, 5, 9] : Fin 3 → ℝ) j)) ∩
    (⋃ j, Set.Icc ((![2, 4, 9] : Fin 3 → ℝ) j) ((![2, 4, 9] : Fin 3 → ℝ) j))).Nonempty :=
  ⟨9, Set.mem_iUnion.2 ⟨2, by simp⟩, Set.mem_iUnion.2 ⟨2, by simp⟩⟩

/-- Malformed: the bound `0`. The empty set is a clique of size `0`, so the feasibility
predicate alone accepts the instance; `WellFormed` rejects it. -/
example : CliqueThreeIntervalFeasible (noEdge 0) ∧
    cliqueThreeIntervalDec (bitEncode (noEdge 0)) = false := by
  have hw : ¬ WellFormed (noEdge 0) := fun h => absurd h.2.1 (by decide)
  exact ⟨⟨∅, by simp, by simp⟩, by simp [cliqueThreeIntervalDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `3` exceeds the two vertices, and a self-loop. -/
example : ¬ WellFormed (edge 3) ∧ ¬ WellFormed ((1, [(0, 0)], 1) : CliqueThreeIntervalInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueThreeIntervalDec [true] = false := by
  have h : bitDecode (α := CliqueThreeIntervalInstance) [true] = none := rfl
  simp [cliqueThreeIntervalDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval
