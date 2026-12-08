/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueHamiltonianDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : GraphColoringInstance) :
    cliqueHamiltonianDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueHamiltonianFeasible i := by
  simp [cliqueHamiltonianDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2`, with the bound `3`. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (2, 0)], 3)

/-- The triangle is Hamiltonian: its three edges form a cycle through every vertex. -/
private theorem isHamiltonian_triangle : (Graph triangle).IsHamiltonian := by
  intro _
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)),
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2 ⟨?_, fun v => ?_⟩⟩
  · rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩ <;>
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      decide
  · fin_cases v <;> simp

/-- The Hamiltonian triangle is a clique of size `3`. -/
example : cliqueHamiltonianDec (bitEncode triangle) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, le_rfl,
    le_rfl, isHamiltonian_triangle⟩, Finset.univ, by simp, fun u _ v _ h => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A graph on two vertices is malformed here, although its edge is a clique of size `2`. -/
example :
    CliqueHamiltonianFeasible ((2, [(0, 1)], 2) : GraphColoringInstance) ∧
      cliqueHamiltonianDec (bitEncode ((2, [(0, 1)], 2) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : GraphColoringInstance) :=
    fun h => absurd h.2.2.2.1 (by decide)
  refine ⟨⟨Finset.univ, by simp, fun u _ v _ h => ?_⟩,
    by simp [cliqueHamiltonianDec, bitDecode_bitEncode, hw]⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A lone continuation bit is a truncated instance encoding. -/
example : cliqueHamiltonianDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [cliqueHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian
