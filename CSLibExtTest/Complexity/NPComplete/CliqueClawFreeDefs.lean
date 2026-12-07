/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueClawFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CliqueClawFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueClawFreeInstance) :
    cliqueClawFreeDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueClawFreeFeasible i := by
  simp [cliqueClawFreeDec, bitDecode_bitEncode]

/-- A graph on three vertices has no claw, which needs four distinct vertices. -/
private theorem isClawFree_of_three (i : CliqueClawFreeInstance) (h : i.1 = 3) :
    (Graph i).IsClawFree := by
  obtain ⟨n, E, K⟩ := i
  dsimp only at h
  subst h
  rintro ⟨c, l₁, l₂, l₃, h₁, h₂, h₃, h₄, h₅, h₆, -⟩
  fin_cases c <;> fin_cases l₁ <;> fin_cases l₂ <;> fin_cases l₃ <;> simp_all

/-- The triangle is a clique of size three: accepted with `K = 3`. -/
example : cliqueClawFreeDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance) :=
    ⟨by decide, isClawFree_of_three _ rfl, by decide, le_rfl⟩
  have hf : CliqueClawFreeFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) : CliqueClawFreeInstance) :=
    ⟨Finset.univ, by simp, fun x _ y _ hxy => by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases x <;> fin_cases y <;> simp_all⟩
  simp [cliqueClawFreeDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is a well-formed claw-free instance whose only 3-set misses the edge
`{0, 2}`: rejected with `K = 3`. -/
example : cliqueClawFreeDec
    (bitEncode ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance) :=
    ⟨by decide, isClawFree_of_three _ rfl, by decide, le_rfl⟩
  have hf : ¬ CliqueClawFreeFeasible ((3, [(0, 1), (1, 2)], 3) : CliqueClawFreeInstance) := by
    rintro ⟨S, hS, hc⟩
    have h3 : S.card ≤ 3 := by simpa using S.card_le_univ
    dsimp only at hS
    have hu : S = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    subst hu
    have h := hc (Finset.mem_coe.2 (Finset.mem_univ (0 : Fin 3)))
      (Finset.mem_coe.2 (Finset.mem_univ 2)) (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  simp [cliqueClawFreeDec, bitDecode_bitEncode, hw, hf]

/-- The claw has the clique `{0, 1}` of size two, but it is a claw: the claw-free clause
rejects it. -/
example : CliqueClawFreeFeasible ((4, [(0, 1), (0, 2), (0, 3)], 2) : CliqueClawFreeInstance) ∧
    cliqueClawFreeDec
      (bitEncode ((4, [(0, 1), (0, 2), (0, 3)], 2) : CliqueClawFreeInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)], 2) : CliqueClawFreeInstance) := by
    rintro ⟨-, h, -⟩
    apply h
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨⟨{0, 1}, by decide, ?_⟩, by simp [cliqueClawFreeDec, bitDecode_bitEncode, hw]⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  intro
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The bound `0` is met by the empty clique, but the instance must have `0 < K`. -/
example : CliqueClawFreeFeasible ((2, [(0, 1)], 0) : CliqueClawFreeInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : CliqueClawFreeInstance) :=
  ⟨⟨∅, le_rfl, by simp⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- A bound above the number of vertices is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : CliqueClawFreeInstance) := fun h =>
  absurd h.2.2.2 (by decide)

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(0, 0)], 1) : CliqueClawFreeInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueClawFreeDec [true] = false := by
  have h : bitDecode (α := CliqueClawFreeInstance) [true] = none := rfl
  simp [cliqueClawFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueClawFree
