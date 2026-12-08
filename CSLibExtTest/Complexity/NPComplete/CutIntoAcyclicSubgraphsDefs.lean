/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CutIntoAcyclicSubgraphsInstance) :
    cutIntoAcyclicSubgraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ CutIntoAcyclicSubgraphsFeasible i := by
  simp [cutIntoAcyclicSubgraphsDec, bitDecode_bitEncode]

/-- The two-cycle `0 → 1 → 0`. -/
private abbrev twoCycle : CutIntoAcyclicSubgraphsInstance := (2, [(0, 1), (1, 0)])

/-- All six arcs between three vertices. -/
private abbrev complete3 : CutIntoAcyclicSubgraphsInstance :=
  (3, [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)])

/-- A loop is a directed cycle of length one: `IsDirectedCycle` with `m = 0` and both entries
equal. -/
example : SimpleGraph.IsDirectedCycle (fun u v : Fin 1 => ((u : ℕ), (v : ℕ)) ∈ [(0, 0)]) 0
    (fun _ => 0) :=
  ⟨rfl, fun _ => by simp⟩

/-- Giving the two vertices different colours leaves no monochromatic cycle: such a cycle would
need a loop. -/
private theorem twoCycle_feasible : CutIntoAcyclicSubgraphsFeasible twoCycle := by
  refine ⟨fun v => v, fun m f hcyc ⟨col, hcol⟩ => ?_⟩
  have harc := hcyc.2 0
  have e : f (Fin.castSucc 0) = f (Fin.succ 0) := (hcol _).trans (hcol _).symm
  rw [e] at harc
  have noLoop : ∀ v : Fin 2, ((v : ℕ), (v : ℕ)) ∉ [(0, 1), (1, 0)] := by decide
  exact noLoop _ harc

/-- The decision problem accepts the two-cycle. -/
example : cutIntoAcyclicSubgraphsDec (bitEncode twoCycle) = true := by
  have hw : WellFormed twoCycle := by unfold WellFormed; decide
  simp [cutIntoAcyclicSubgraphsDec, bitDecode_bitEncode, hw, twoCycle_feasible]

/-- Two colours on three vertices repeat a colour, and the two-cycle between those vertices is
monochromatic. -/
private theorem complete3_infeasible : ¬ CutIntoAcyclicSubgraphsFeasible complete3 := by
  rintro ⟨c, hc⟩
  have pigeon : ∀ c : Fin 3 → Fin 2, ∃ u v, u ≠ v ∧ c u = c v := by decide
  obtain ⟨u, v, huv, hcuv⟩ := pigeon c
  have arcs : ∀ a b : Fin 3, a ≠ b →
      ((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)] := by decide
  refine hc 1 (fun j => if (j : ℕ) = 1 then v else u) ⟨rfl, fun j => ?_⟩ ⟨c u, fun j => ?_⟩
  · fin_cases j
    · exact arcs u v huv
    · exact arcs v u huv.symm
  · by_cases h : (j : ℕ) = 1 <;> simp [h, hcuv]

/-- The decision problem rejects the well-formed complete digraph on three vertices. -/
example : WellFormed complete3 ∧ cutIntoAcyclicSubgraphsDec (bitEncode complete3) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [cutIntoAcyclicSubgraphsDec, bitDecode_bitEncode, complete3_infeasible]

/-- An arc to the missing vertex `5` is no arc of the graph, so there is no cycle and the
instance is feasible, but malformed. -/
example : CutIntoAcyclicSubgraphsFeasible ((2, [(0, 5)]) : CutIntoAcyclicSubgraphsInstance) ∧
    ¬ WellFormed ((2, [(0, 5)]) : CutIntoAcyclicSubgraphsInstance) := by
  refine ⟨⟨fun _ => 0, fun m f hcyc _ => ?_⟩, by unfold WellFormed; decide⟩
  have harc := hcyc.2 0
  have hlt := (f (Fin.succ 0)).2
  change ((f (Fin.castSucc 0) : ℕ), (f (Fin.succ 0) : ℕ)) ∈ [(0, 5)] at harc
  simp only [List.mem_singleton, Prod.mk.injEq] at harc
  change (f (Fin.succ 0) : ℕ) < 2 at hlt
  omega

/-- Malformed: a loop, and a repeated arc. -/
example : ¬ WellFormed ((1, [(0, 0)]) : CutIntoAcyclicSubgraphsInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)]) : CutIntoAcyclicSubgraphsInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cutIntoAcyclicSubgraphsDec [true] = false := by
  have h : bitDecode (α := CutIntoAcyclicSubgraphsInstance) [true] = none := rfl
  simp [cutIntoAcyclicSubgraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs
