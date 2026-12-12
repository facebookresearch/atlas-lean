/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalLinearArrangementBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLinearArrangementBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MinimumLinearArrangement (MinimumLinearArrangementInstance
  MinimumLinearArrangementFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumLinearArrangementInstance) :
    optimalLinearArrangementBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumLinearArrangementFeasible i := by
  simp [optimalLinearArrangementBipartiteDec, bitDecode_bitEncode]

/-- A numbering of three vertices is one of the six orders. -/
private theorem perm3 (perm : List ℕ) (hp : perm.Perm (List.range 3)) :
    perm ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] := by
  have hl := hp.length_eq
  have hn := hp.nodup_iff.mpr List.nodup_range
  have hm : ∀ x ∈ perm, x < 3 := fun x hx => List.mem_range.mp (hp.subset hx)
  rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hl
  have ha := hm a (by simp)
  have hb := hm b (by simp)
  have hc := hm c (by simp)
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

/-- Whatever the numbering, the two edges of the path `0 - 1 - 2` have total length at least
`2`. -/
private theorem p3_not_feasible :
    ¬ MinimumLinearArrangementFeasible ((3, [(0, 1), (1, 2)],
        1) : MinimumLinearArrangementInstance) := by
  rintro ⟨perm, hp, hsum⟩
  have key : ∀ p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]],
      1 < ([(0, 1), (1, 2)].map fun e : ℕ × ℕ => Nat.dist (p.idxOf e.1) (p.idxOf e.2)).sum := by
    decide
  exact absurd hsum (not_le.mpr (key perm (perm3 perm hp)))

/-- The numbering `0, 1, 2` gives the path total length `2`. -/
private theorem p3_feasible :
    MinimumLinearArrangementFeasible ((3, [(0, 1), (1, 2)],
        2) : MinimumLinearArrangementInstance) :=
  ⟨[0, 1, 2], (show [0, 1, 2].Perm (List.range 3) by decide), by decide⟩

/-- A 2-coloring by parity shows an edge-list graph bipartite when every listed edge joins
vertices of different parity. -/
private theorem isBipartite_of_parity (n : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 % 2 ≠ e.2 % 2) : (Cslib.Complexity.Karp.edgeGraph n es).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ two_pos⟩) fun {u v} huv e => by
    have e' : (u : ℕ) % 2 = (v : ℕ) % 2 := congrArg Fin.val e
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with h' | h'
    · exact h _ h' e'
    · exact h _ h' e'.symm⟩

/-- The path is bipartite with total length `2`: the decision problem accepts the bound `2`. -/
example : optimalLinearArrangementBipartiteDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : MinimumLinearArrangementInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : MinimumLinearArrangementInstance) :=
    ⟨by unfold MinimumLinearArrangement.WellFormed; decide,
      isBipartite_of_parity _ _ (by decide), by decide⟩
  simp [optimalLinearArrangementBipartiteDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The bipartite path with bound `1` is well formed but rejected. -/
example : WellFormed ((3, [(0, 1), (1, 2)], 1) : MinimumLinearArrangementInstance) ∧
    optimalLinearArrangementBipartiteDec
      (bitEncode ((3, [(0, 1), (1, 2)], 1) : MinimumLinearArrangementInstance)) = false :=
  ⟨⟨by unfold MinimumLinearArrangement.WellFormed; decide,
      isBipartite_of_parity _ _ (by decide), by decide⟩,
    by simp [optimalLinearArrangementBipartiteDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- The triangle has total length `4` in the order `0, 1, 2`, but it is not bipartite: the
decision problem rejects the bound `4`. -/
example : MinimumLinearArrangementFeasible
      ((3, [(0, 1), (1, 2), (0, 2)], 4) : MinimumLinearArrangementInstance) ∧
    optimalLinearArrangementBipartiteDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
          4) : MinimumLinearArrangementInstance)) = false := by
  have htop : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
    ext u v
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have h : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 4) : MinimumLinearArrangementInstance) := by
    rintro ⟨-, hb, -⟩
    have hc := hb.cliqueFree (show 2 < 3 by decide)
    rw [show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ from htop] at hc
    exact hc Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  exact ⟨⟨[0, 1, 2], (show [0, 1, 2].Perm (List.range 3) by decide), by decide⟩,
    by simp [optimalLinearArrangementBipartiteDec, bitDecode_bitEncode, h]⟩

/-- The bound must be positive: with no edges the bound `0` is met, but it is malformed. -/
example : MinimumLinearArrangementFeasible ((2, [], 0) : MinimumLinearArrangementInstance) ∧
    ¬ WellFormed ((2, [], 0) : MinimumLinearArrangementInstance) :=
  ⟨⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), by decide⟩,
    fun h => absurd h.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : optimalLinearArrangementBipartiteDec [true] = false := by
  have h : bitDecode (α := MinimumLinearArrangementInstance) [true] = none := rfl
  simp [optimalLinearArrangementBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimalLinearArrangementBipartite
