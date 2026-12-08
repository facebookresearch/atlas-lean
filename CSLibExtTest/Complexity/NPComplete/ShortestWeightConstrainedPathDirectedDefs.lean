/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestWeightConstrainedPathDirectedDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestWeightConstrainedPathDirected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ShortestWeightConstrainedPath

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ShortestWeightConstrainedPathInstance) :
    shortestWeightConstrainedPathDirectedDec (bitEncode i) = true ↔
      WellFormed i ∧ ShortestWeightConstrainedPathDirectedFeasible i := by
  simp [shortestWeightConstrainedPathDirectedDec, bitDecode_bitEncode]

/-- A vertex of a chain other than its last one has an arc out of it. -/
private theorem exists_next {R : ℕ → ℕ → Prop} :
    ∀ {p : List ℕ}, p.IsChain R → ∀ x ∈ p, p.getLast? ≠ some x → ∃ y, R x y
  | [], _, x, hx, _ => absurd hx (by simp)
  | [a], _, x, hx, hl => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact absurd rfl hl
  | a :: b :: l, hc, x, hx, hl => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hc.1⟩
    · exact exists_next hc.2 x hx (by simpa using hl)

/-- The arc `0 → 1` of length `2` and weight `w`, from `0` to `1`, with length bound `K` and
weight bound `W`. -/
private abbrev arc (w K W : ℕ) : ShortestWeightConstrainedPathInstance := (2, [(0, 1, 2, w)], 0, 1,
    K, W)

/-- `arcData` reads an arc only in its own direction. -/
example : arcData (arc 3 2 3) 0 1 = (2, 3) ∧ arcData (arc 3 2 3) 1 0 = (0, 0) := by decide

/-- The only directed path from `0` to `1` along the single arc `0 → 1` is `0, 1`. -/
private theorem arc_path (w K W : ℕ) (p : List ℕ)
    (hp : DirectedTwoDisjointConnectingPaths.IsDirectedPath (arcs (arc w K W)) 0 1 p) :
    p = [0, 1] := by
  obtain ⟨hs, ht, -, hc⟩ := hp
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at hs
  · simp at hs ht
    omega
  · simp only [List.head?_cons, Option.some.injEq] at hs
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ht
    rw [hs, ht]
  · rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    have hb : b = 1 := by simpa [arcs] using hc.1
    subst hb
    simpa [arcs] using hc.2.1

/-- The arc itself is a directed path of length `2` and weight `w`. -/
private theorem arc_feasible (w K W : ℕ) (hK : 2 ≤ K) (hW : w ≤ W) :
    ShortestWeightConstrainedPathDirectedFeasible (arc w K W) :=
  ⟨[0, 1], ⟨rfl, rfl, by decide, by simp [arcs]⟩, by simpa [arcData] using hW,
    by simpa [arcData] using hK⟩

/-- The arc with weight `3` meets the bounds `2` and `3`: accepted. -/
example : shortestWeightConstrainedPathDirectedDec (bitEncode (arc 3 2 3)) = true := by
  have hw : WellFormed (arc 3 2 3) := by unfold WellFormed; decide
  simp [shortestWeightConstrainedPathDirectedDec, bitDecode_bitEncode, hw,
      arc_feasible 3 2 3 le_rfl le_rfl]

/-- The only directed path is the arc, of weight `3`: the well-formed weight bound `2` is
rejected. -/
example : WellFormed (arc 3 2 2) ∧
    shortestWeightConstrainedPathDirectedDec (bitEncode (arc 3 2 2)) = false := by
  have h : ¬ ShortestWeightConstrainedPathDirectedFeasible (arc 3 2 2) := by
    rintro ⟨p, hp, hw, -⟩
    rw [arc_path 3 2 2 p hp] at hw
    exact absurd hw (by decide)
  exact ⟨by unfold WellFormed; decide,
    by simp [shortestWeightConstrainedPathDirectedDec, bitDecode_bitEncode, h]⟩

/-- Direction matters: with only the arc `1 → 0` there is no directed path from `0` to `1`,
although the undirected version would accept the edge. -/
example : WellFormed ((2, [(1, 0, 2, 3)], 0, 1, 2, 3) : ShortestWeightConstrainedPathInstance) ∧
    ¬ ShortestWeightConstrainedPathDirectedFeasible ((2, [(1, 0, 2, 3)], 0, 1, 2,
        3) : ShortestWeightConstrainedPathInstance) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨p, ⟨hs, ht, -, hc⟩, -⟩
  obtain ⟨y, hy⟩ := exists_next hc 0 (List.mem_of_mem_head? hs) (by rw [ht]; decide)
  simp [arcs] at hy

/-- Weights must be positive: a weight-`0` arc meets any weight bound, but it is malformed. -/
example : ShortestWeightConstrainedPathDirectedFeasible (arc 0 2 1) ∧ ¬ WellFormed (arc 0 2 1) :=
  ⟨arc_feasible 0 2 1 le_rfl (by decide), by unfold WellFormed; decide⟩

/-- Unlike the undirected version, two opposite arcs are allowed. -/
example :
    WellFormed ((2, [(0, 1, 2, 3), (1, 0, 2, 3)], 0, 1, 2,
        3) : ShortestWeightConstrainedPathInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : shortestWeightConstrainedPathDirectedDec [true] = false := by
  have h : bitDecode (α := ShortestWeightConstrainedPathInstance) [true] = none := rfl
  simp [shortestWeightConstrainedPathDirectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestWeightConstrainedPathDirected
