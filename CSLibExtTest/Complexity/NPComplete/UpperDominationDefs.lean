/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UpperDominationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UpperDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance Graph)

/-- Two vertices without an edge, bound `2`. -/
private abbrev apart : DominatingSetInstance := (2, [], 2)

/-- Two vertices joined by an edge, bound `2`. -/
private abbrev edge : DominatingSetInstance := (2, [(0, 1)], 2)

example (i : DominatingSetInstance) :
    upperDominationDec (bitEncode i) = true ↔ WellFormed i ∧ UpperDominationFeasible i := by
  simp [upperDominationDec, bitDecode_bitEncode]

/-- Without edges a set dominates only if it contains every vertex. -/
private theorem apart_dominating (S : Set (Fin 2)) :
    (Graph apart).IsDominating S ↔ S = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun v => ?_
    rcases h v with hv | ⟨u, -, hu⟩
    · exact hv
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  · rintro rfl v; exact Or.inl trivial

/-- Both vertices form a minimal dominating set of size `2`. -/
private theorem apart_feasible : UpperDominationFeasible apart := by
  refine ⟨Finset.univ, le_rfl, ?_⟩
  refine ⟨(apart_dominating _).mpr (by simp), fun T hT _ => ?_⟩
  rw [(apart_dominating T).mp hT]
  exact Set.subset_univ _

/-- On an edge one end dominates, so the only set of size `2` is not minimal. -/
private theorem edge_infeasible : ¬ UpperDominationFeasible edge := by
  rintro ⟨S, hS, hmin⟩
  have hc : S.card = Fintype.card (Fin 2) := le_antisymm S.card_le_univ (by simpa using hS)
  have hu : (S : Set (Fin 2)) = Set.univ := by rw [Finset.eq_univ_of_card S hc]; simp
  have hdom : (Graph edge).IsDominating ({0} : Set (Fin 2)) := by
    intro v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  have := hmin.2 hdom (by rw [hu]; exact Set.subset_univ _)
  rw [hu] at this
  exact absurd (this (Set.mem_univ (⟨1, by decide⟩ : Fin 2))) (by simp)

/-- The decision problem accepts the encoding of `apart`. -/
example : upperDominationDec (bitEncode apart) = true := by
  have hw : WellFormed apart := by unfold WellFormed DominatingSet.WellFormed; decide
  simp [upperDominationDec, bitDecode_bitEncode, hw, apart_feasible]

/-- It rejects the encoding of the well-formed instance `edge`. -/
example : WellFormed edge ∧ upperDominationDec (bitEncode edge) = false := by
  refine ⟨by unfold WellFormed DominatingSet.WellFormed; decide, ?_⟩
  simp [upperDominationDec, bitDecode_bitEncode, edge_infeasible]

/-- Malformed: a bound above the number of vertices, or the bound `0`. -/
example : ¬ WellFormed ((2, [], 3) : DominatingSetInstance) ∧
    ¬ WellFormed ((2, [], 0) : DominatingSetInstance) := by
  unfold WellFormed DominatingSet.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : upperDominationDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [upperDominationDec, h]

end MetaMathlibExt.Complexity.NPComplete.UpperDomination
