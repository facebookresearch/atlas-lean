/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetLocallyConnectedDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetLocallyConnectedDec, bitDecode_bitEncode]

private theorem adj_iff (i : TriangleFreeIndependentSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : TriangleFreeIndependentSetInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A finset with no two adjacent members is independent. -/
private theorem indep_of (i : TriangleFreeIndependentSetInstance) (s : Finset (Fin i.1))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ (Graph i).Adj u v) :
    (Graph i).IsIndepSet (s : Set (Fin i.1)) :=
  fun u hu v hv huv => h u hu v hv huv


/-- The triangle with bound `K = 1`. -/
private abbrev k3 : TriangleFreeIndependentSetInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 1)

/-- The triangle with bound `K = 2`. -/
private abbrev k3Two : TriangleFreeIndependentSetInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 2)

/-- The path `0 - 1 - 2` with bound `K = 2`. -/
private abbrev p3 : TriangleFreeIndependentSetInstance :=
  (3, [(0, 1), (1, 2)], 2)

/-- One vertex, no edges, bound `K = 1`. -/
private abbrev point : TriangleFreeIndependentSetInstance :=
  (1, [], 1)

private theorem k3_graph : Graph k3 = ⊤ := by
  ext u w
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases w <;> decide

/-- In the triangle each neighbourhood is the other two vertices, which are adjacent. -/
private theorem k3_local : ∀ v, ((Graph k3).induce ((Graph k3).neighborSet v)).Connected := by
  intro v
  rw [k3_graph, SimpleGraph.induce_top]
  have : Nonempty ↥((⊤ : SimpleGraph (Fin 3)).neighborSet v) :=
    ⟨⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩⟩
  exact SimpleGraph.connected_top

/-- One vertex is an independent set of size `1`. -/
private theorem k3_feasible : TriangleFreeIndependentSetFeasible k3 :=
  ⟨{0}, by decide, indep_of _ _ (by decide)⟩

/-- Any two vertices of the triangle are adjacent. -/
private theorem k3Two_infeasible : ¬ TriangleFreeIndependentSetFeasible k3Two := by
  rintro ⟨s, hs, hind⟩
  have h : ∀ s : Finset (Fin 3), 2 ≤ s.card → ∃ u ∈ s, ∃ w ∈ s, (Graph k3Two).Adj u w := by
    decide
  obtain ⟨u, hu, w, hw, huw⟩ := h s hs
  exact hind hu hw huw.ne huw

/-- The ends `0` and `2` of the path are independent. -/
private theorem p3_feasible : TriangleFreeIndependentSetFeasible p3 :=
  ⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩

/-- The decision problem accepts the triangle with `K = 1`. -/
example : independentSetLocallyConnectedDec (bitEncode k3) = true := by
  have hw : WellFormed k3 := ⟨by decide, by decide, by decide, k3_local⟩
  simp [independentSetLocallyConnectedDec, bitDecode_bitEncode, hw, k3_feasible]

/-- The triangle with `K = 2` is well formed (its neighbourhoods are the same as for `K = 1`) but
has no independent set of size `2`: rejected. -/
example : independentSetLocallyConnectedDec (bitEncode k3Two) = false := by
  have hw : WellFormed k3Two := ⟨by decide, by decide, by decide, k3_local⟩
  simp [independentSetLocallyConnectedDec, bitDecode_bitEncode, hw, k3Two_infeasible]

/-- The neighbourhood `{0, 2}` of the middle vertex of the path has no edge, so it is not
connected: the path has the independent set `{0, 2}`, but the problem rejects it. -/
example : TriangleFreeIndependentSetFeasible p3 ∧
    independentSetLocallyConnectedDec (bitEncode p3) = false := by
  have hside : ∀ u w : Fin 3, (Graph p3).Adj 1 u → (Graph p3).Adj 1 w → u = 0 → w ≠ 0 →
      ¬ (Graph p3).Adj u w := by decide
  have hw : ¬ WellFormed p3 := by
    rintro ⟨-, -, -, h⟩
    obtain ⟨p⟩ := (h 1).preconnected ⟨0, by decide⟩ ⟨2, by decide⟩
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 = 0} rfl (by decide)
    have hd := d.adj
    rw [SimpleGraph.comap_adj] at hd
    exact hside _ _ d.fst.2 d.snd.2 h1 h2 hd
  exact ⟨p3_feasible, by simp [independentSetLocallyConnectedDec, bitDecode_bitEncode, hw]⟩

/-- Connectedness asks for a nonempty graph, so a vertex with no neighbours makes a graph not
locally connected: a single vertex has the independent set `{0}`, but the problem rejects it. -/
example : TriangleFreeIndependentSetFeasible point ∧
    independentSetLocallyConnectedDec (bitEncode point) = false := by
  have hw : ¬ WellFormed point := by
    rintro ⟨-, -, -, h⟩
    obtain ⟨⟨w, hw⟩⟩ := (h 0).nonempty
    exact (SimpleGraph.mem_neighborSet _ _ _ |>.1 hw).ne (Subsingleton.elim _ _)
  exact ⟨⟨{0}, by decide, indep_of _ _ (by decide)⟩,
    by simp [independentSetLocallyConnectedDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
