/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HarmoniousColoringDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HarmoniousColoringInstance) :
    harmoniousColoringDec (bitEncode i) = true ↔ WellFormed i ∧ HarmoniousColoringFeasible i := by
  simp [harmoniousColoringDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HarmoniousColoringInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The path `0 - 1 - 2` with `K` colors. -/
private abbrev path (K : ℕ) : HarmoniousColoringInstance := (3, [(0, 1), (1, 2)], K)

/-- Three distinct colors on the path give its two edges the color pairs `{0, 1}` and `{1, 2}`: the
decision problem accepts `K = 3`. -/
example : harmoniousColoringDec (bitEncode (path 3)) = true := by
  let : DecidableRel (Graph (path 3)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (path 3) u v).symm
  have hw : WellFormed (path 3) := by unfold WellFormed; decide
  have hf : HarmoniousColoringFeasible (path 3) :=
    ⟨SimpleGraph.Coloring.mk id fun h => h.ne, by unfold IsHarmonious; decide⟩
  simp [harmoniousColoringDec, bitDecode_bitEncode, hw, hf]

/-- A proper 2-coloring of the path colors both ends alike, so both edges get the pair `{0, 1}`:
no harmonious 2-coloring, and the decision problem rejects `K = 2`. -/
example : WellFormed (path 2) ∧ harmoniousColoringDec (bitEncode (path 2)) = false := by
  let : DecidableRel (Graph (path 2)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (path 2) u v).symm
  have hf : ¬ HarmoniousColoringFeasible (path 2) := by
    rintro ⟨c, hc⟩
    have key : ∀ g : Fin 3 → Fin 2, (∀ u v, (Graph (path 2)).Adj u v → g u ≠ g v) →
        ¬ ∀ u v x y : Fin 3, (Graph (path 2)).Adj u v → (Graph (path 2)).Adj x y →
          s(g u, g v) = s(g x, g y) → s(u, v) = s(x, y) := by decide
    exact key c (fun u v h => c.valid h) hc
  exact ⟨by unfold WellFormed; decide, by simp [harmoniousColoringDec, bitDecode_bitEncode, hf]⟩

/-- A proper coloring is not enough: the 2-coloring `0, 1, 0` of the path is proper but not
harmonious. -/
example : ¬ IsHarmonious (SimpleGraph.Coloring.mk (G := Graph (path 2))
    (![0, 1, 0] : Fin 3 → Fin 2) fun {u v} h => by
      rw [graph_adj] at h
      fin_cases u <;> fin_cases v <;> simp_all) := by
  let : DecidableRel (Graph (path 2)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (path 2) u v).symm
  unfold IsHarmonious
  decide

/-- No vertices and no colors is feasible (the empty coloring is harmonious), but `K` must be
positive. -/
example : HarmoniousColoringFeasible ((0, [], 0) : HarmoniousColoringInstance) ∧ ¬ WellFormed ((0,
    [], 0) : HarmoniousColoringInstance) :=
  ⟨⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0, fun u => u.elim0⟩,
    by unfold WellFormed; decide⟩

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 1)], 3) : HarmoniousColoringInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : harmoniousColoringDec [true] = false := by
  have h : bitDecode (α := HarmoniousColoringInstance) [true] = none := rfl
  simp [harmoniousColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
