/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NumberlinkWithObstaclesDefs
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace MetaMathlibExt.Complexity.NPComplete.NumberlinkWithObstacles

open ZigZagNumberlink (ZigZagNumberlinkInstance rows cols Grid square)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NumberlinkWithObstaclesInstance) :
    numberlinkWithObstaclesDec (bitEncode i) = true ↔
      WellFormed i ∧ NumberlinkWithObstaclesFeasible i := by
  simp [numberlinkWithObstaclesDec, bitDecode_bitEncode]

/-- Adjacency in the grid of a board: the squares differ by one in one coordinate. -/
private theorem grid_adj (b : ZigZagNumberlinkInstance) (x y : Fin (rows b) × Fin (cols b)) :
    (Grid b).Adj x y ↔ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1) ∧ x.2 = y.2 ∨
      ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2) ∧ x.1 = y.1 := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]

/-- The board `1 1` without obstacles. -/
private abbrev pairBoard (obs : List (ℕ × ℕ)) : NumberlinkWithObstaclesInstance :=
  ([[1, 1]], obs)

/-- Any two distinct squares of `1 1` are adjacent. -/
private theorem pair_adj : ∀ s t : Fin (rows [[1, 1]]) × Fin (cols [[1, 1]]), s ≠ t →
    (Grid [[1, 1]]).Adj s t := by
  intro s t h
  rw [grid_adj]
  revert s t h
  decide

/-- Every square of `1 1` is one of any two distinct squares. -/
private theorem pair_all : ∀ x s t : Fin (rows [[1, 1]]) × Fin (cols [[1, 1]]), s ≠ t →
    x = s ∨ x = t := by
  decide

/-- Every square of `1 1` carries the label `1`. -/
private theorem pair_sq :
    ∀ s : Fin (rows [[1, 1]]) × Fin (cols [[1, 1]]), square [[1, 1]] s = 1 := by
  decide

/-- On `1 1` every square is owned by `1`, and the two terminals are joined by the edge between
them; no obstacle is on the board. -/
private theorem pairBoard_feasible (obs : List (ℕ × ℕ)) (hobs : ∀ o ∈ obs, 1 ≤ o.1) :
    NumberlinkWithObstaclesFeasible (pairBoard obs) := by
  refine ⟨fun _ => 1, fun x hx => absurd (hobs _ hx) (by have := x.1.isLt; simp at this ⊢),
    fun s t hs hst hne => ?_⟩
  have hadj := pair_adj s t hne
  refine ⟨hadj.toWalk, ?_, fun x => ?_⟩
  · simp [SimpleGraph.Walk.cons_isPath_iff, hne]
  · rw [pair_sq s]
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    exact iff_of_true (pair_all x s t hne) trivial

/-- The squares of the board `1 0 1`. -/
private abbrev Sq3 : Type := Fin (rows [[1, 0, 1]]) × Fin (cols [[1, 0, 1]])

/-- The square `(0, 0)` of the board `1 0 1`. -/
private abbrev p00 : Sq3 := (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The square `(0, 1)` of the board `1 0 1`. -/
private abbrev p01 : Sq3 := (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- The square `(0, 2)` of the board `1 0 1`. -/
private abbrev p02 : Sq3 := (⟨0, by decide⟩, ⟨2, by decide⟩)

/-- The terminals of `1 0 1` are `(0, 0)` and `(0, 2)`, both labeled `1`. -/
private theorem row3_terminal : ∀ s : Sq3, 0 < square [[1, 0, 1]] s →
    (s = p00 ∨ s = p02) ∧ square [[1, 0, 1]] s = 1 := by
  decide

/-- Every square of `1 0 1` is one of the three. -/
private theorem row3_all : ∀ x : Sq3, x = p00 ∨ x = p01 ∨ x = p02 := by decide

/-- The only neighbour of `(0, 0)` on a one-row, three-column board is `(0, 1)`. -/
private theorem row3_nbr : ∀ y : Sq3, (Grid [[1, 0, 1]]).Adj p00 y → y = p01 := by
  intro y hy
  rw [grid_adj] at hy
  revert y
  decide

/-- The squares `(0, 0)`, `(0, 1)` and `(0, 2)` are adjacent in a row. -/
private theorem row3_adj : (Grid [[1, 0, 1]]).Adj p00 p01 ∧ (Grid [[1, 0, 1]]).Adj p01 p02 := by
  rw [grid_adj, grid_adj]
  decide

/-- The board `1 0 1` with an obstacle on its middle square. -/
private abbrev blocked : NumberlinkWithObstaclesInstance := ([[1, 0, 1]], [(0, 1)])

/-- Every walk from the left terminal leaves `(0, 0)` through its only neighbour `(0, 1)`, the
obstacle, which no path may use. -/
private theorem blocked_infeasible : ¬ NumberlinkWithObstaclesFeasible blocked := by
  rintro ⟨owner, hobs, hpath⟩
  obtain ⟨p, -, hsupp⟩ := hpath p00 p02 (by decide) (by decide) (by decide)
  obtain ⟨d, hd, h1, -⟩ := p.exists_boundary_dart
    ({p00} : Set (Fin (rows blocked.1) × Fin (cols blocked.1))) rfl
    (fun h => absurd (Set.mem_singleton_iff.mp h) (by decide))
  have hsnd : d.snd = p01 := row3_nbr _ (Set.mem_singleton_iff.mp h1 ▸ d.adj)
  have hmem := p.dart_snd_mem_support_of_mem_darts hd
  rw [hsnd] at hmem
  have h0 := hobs p01 (by decide)
  have h1' := h0.symm.trans ((hsupp _).mp hmem)
  exact absurd h1' (by decide)

/-- The decision problem accepts the encoding of the board `1 1`. -/
example : numberlinkWithObstaclesDec (bitEncode (pairBoard [])) = true := by
  have hw : WellFormed (pairBoard []) := by
    unfold WellFormed ZigZagNumberlink.WellFormed; decide
  simp [numberlinkWithObstaclesDec, bitDecode_bitEncode, hw,
    pairBoard_feasible [] (by simp)]

/-- It rejects the encoding of the well-formed instance `blocked`. -/
example : WellFormed blocked ∧ numberlinkWithObstaclesDec (bitEncode blocked) = false := by
  refine ⟨by unfold WellFormed ZigZagNumberlink.WellFormed; decide, ?_⟩
  simp [numberlinkWithObstaclesDec, bitDecode_bitEncode, blocked_infeasible]

/-- Without the obstacle, `1 0 1` is solved by the path through the middle square. -/
example : NumberlinkWithObstaclesFeasible ([[1, 0, 1]], []) := by
  refine ⟨fun _ => 1, fun x hx => by simp at hx, fun s t hs hst hne => ?_⟩
  obtain ⟨hs', hsq⟩ := row3_terminal s hs
  have ht' := (row3_terminal t (hst ▸ hs)).1
  have hall := row3_all
  rw [hsq]
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · exact absurd rfl hne
  · refine ⟨.cons row3_adj.1 (.cons row3_adj.2 .nil),
      (SimpleGraph.Walk.isPath_def _).mpr (by decide), fun x => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    exact iff_of_true (hall x) trivial
  · refine ⟨.cons row3_adj.2.symm (.cons row3_adj.1.symm .nil),
      (SimpleGraph.Walk.isPath_def _).mpr (by decide), fun x => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    exact iff_of_true (by rcases hall x with h | h | h <;> simp [h]) trivial
  · exact absurd rfl hne

/-- Malformed: an obstacle `(5, 5)` off the board. It constrains nothing, so the feasibility
predicate alone accepts the instance. -/
example : NumberlinkWithObstaclesFeasible (pairBoard [(5, 5)]) ∧
    ¬ WellFormed (pairBoard [(5, 5)]) ∧
    numberlinkWithObstaclesDec (bitEncode (pairBoard [(5, 5)])) = false := by
  have hw : ¬ WellFormed (pairBoard [(5, 5)]) := by
    unfold WellFormed ZigZagNumberlink.WellFormed; decide
  exact ⟨pairBoard_feasible _ (by simp), hw,
    by simp [numberlinkWithObstaclesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an obstacle on a terminal, and an obstacle listed twice. -/
example : ¬ WellFormed (([[1, 0, 1]], [(0, 0)]) : NumberlinkWithObstaclesInstance) ∧
    ¬ WellFormed (([[1, 0, 1]], [(0, 1), (0, 1)]) : NumberlinkWithObstaclesInstance) := by
  unfold WellFormed ZigZagNumberlink.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : numberlinkWithObstaclesDec [true] = false := by
  have h : bitDecode (α := NumberlinkWithObstaclesInstance) [true] = none := rfl
  simp [numberlinkWithObstaclesDec, h]

end MetaMathlibExt.Complexity.NPComplete.NumberlinkWithObstacles
