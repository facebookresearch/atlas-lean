/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestWeightConstrainedPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestWeightConstrainedPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ShortestWeightConstrainedPathInstance) :
    shortestWeightConstrainedPathDec (bitEncode i) = true ↔
      WellFormed i ∧ ShortestWeightConstrainedPathFeasible i := by
  simp [shortestWeightConstrainedPathDec, bitDecode_bitEncode]

/-- The edge `0 - 1` of length `2` and weight `w`, from `0` to `1`, with length bound `K` and
weight bound `W`. -/
private abbrev edge (w K W : ℕ) : ShortestWeightConstrainedPathInstance := (2, [(0, 1, 2, w)], 0,
    1, K, W)

/-- `edgeData` reads the length and weight of an edge in either direction. -/
example : edgeData (edge 3 2 3) 0 1 = (2, 3) ∧ edgeData (edge 3 2 3) 1 0 = (2, 3) := by decide

/-- The endpoints of the edge are adjacent. -/
private theorem edge_adj (w K W : ℕ) :
    (Graph (edge w K W)).Adj ⟨0, show 0 < 2 by decide⟩ ⟨1, show 1 < 2 by decide⟩ := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The edge itself is a path from `0` to `1` of length `2` and weight `w`. -/
private theorem edge_feasible (w K W : ℕ) (hK : 2 ≤ K) (hW : w ≤ W) :
    ShortestWeightConstrainedPathFeasible (edge w K W) :=
  ⟨show 0 < 2 by decide, show 1 < 2 by decide, .cons (edge_adj w K W) .nil, by simp,
    by simpa [edgeData] using hW,
    by simpa [edgeData] using hK⟩

/-- The edge with weight `3` meets the bounds `2` and `3`: accepted. -/
example : shortestWeightConstrainedPathDec (bitEncode (edge 3 2 3)) = true := by
  have hw : WellFormed (edge 3 2 3) := by unfold WellFormed; decide
  simp [shortestWeightConstrainedPathDec, bitDecode_bitEncode, hw,
      edge_feasible 3 2 3 le_rfl le_rfl]

/-- Every path from `0` to `1` starts with the edge, of weight `3`, so the well-formed weight
bound `2` is rejected. -/
example : WellFormed (edge 3 2 2) ∧
    shortestWeightConstrainedPathDec (bitEncode (edge 3 2 2)) = false := by
  have h : ¬ ShortestWeightConstrainedPathFeasible (edge 3 2 2) := by
    rintro ⟨hs, ht, p, -, hw, -⟩
    cases p with
    | @cons _ v _ hadj q =>
      have hv1 : (v : ℕ) = 1 := by
        simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
        have := v.isLt
        change (v : ℕ) < 2 at this
        simp at hadj
        omega
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons] at hw
      rw [hv1] at hw
      have : (edgeData (edge 3 2 2) 0 1).2 = 3 := by decide
      change _ + _ ≤ 2 at hw
      omega
  exact ⟨by unfold WellFormed; decide, by simp [shortestWeightConstrainedPathDec,
      bitDecode_bitEncode, h]⟩

/-- Weights must be positive: a weight-`0` edge meets any weight bound, but it is malformed. -/
example : ShortestWeightConstrainedPathFeasible (edge 0 2 1) ∧ ¬ WellFormed (edge 0 2 1) :=
  ⟨edge_feasible 0 2 1 le_rfl (by decide), by unfold WellFormed; decide⟩

/-- An edge listed in both directions is malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1, 2, 3), (1, 0, 2, 3)], 0, 1, 2,
        3) : ShortestWeightConstrainedPathInstance) := by
  unfold WellFormed; decide

/-- Both bounds must be positive. -/
example : ¬ WellFormed (edge 3 0 3) ∧ ¬ WellFormed (edge 3 2 0) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : shortestWeightConstrainedPathDec [true] = false := by
  have h : bitDecode (α := ShortestWeightConstrainedPathInstance) [true] = none := rfl
  simp [shortestWeightConstrainedPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestWeightConstrainedPath
