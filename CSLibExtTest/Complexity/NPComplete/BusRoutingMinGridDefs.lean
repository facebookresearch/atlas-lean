/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BusRoutingMinGridDefs
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid

open BusRouting (BusRoutingInstance closureWeight InPathClosure toMustPairs)
open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BusRoutingInstance) :
    busRoutingMinGridDec (bitEncode i) = true ↔ WellFormed i ∧ BusRoutingMinGridFeasible i := by
  simp [busRoutingMinGridDec, bitDecode_bitEncode]

/-- The `1 × 2` grid: the arc `0 → 1` of weight `5`, from the corner `0` to the corner `1`, with
bound `B`. -/
private abbrev grid12 (B : ℕ) : BusRoutingInstance := (2, [(0, 1)], 0, 1, [((0, 1), 5)], B)

/-- The grid arcs of the `1 × 2` and `2 × 2` grids: east arcs within a row, south arcs between
rows, and nothing else. -/
example : IsGridArc 1 2 (0, 1) ∧ ¬ IsGridArc 1 2 (1, 0) ∧ IsGridArc 2 2 (0, 2) ∧
    IsGridArc 2 2 (1, 3) ∧ ¬ IsGridArc 2 2 (1, 2) := by
  unfold IsGridArc; decide

/-- The only directed path from `0` to `1` along the single arc is `0, 1`. -/
private theorem path_eq {p : List ℕ} (hp : IsDirectedPath [(0, 1)] 0 1 p) : p = [0, 1] := by
  obtain ⟨hh, hl, -, hc⟩ := hp
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at hh
  · simp at hh hl; omega
  · simp at hh hl; simp [hh, hl]
  · simp only [List.isChain_cons_cons, List.mem_singleton, Prod.mk.injEq] at hc
    omega

/-- The weight of the path `0, 1` is the weight `5` of its one closure pair. -/
private theorem weight_01 : closureWeight [((0, 1), 5)] [0, 1] = 5 := by
  have h : InPathClosure [0, 1] 0 1 := .single (by decide)
  simp [closureWeight, h]

/-- The `1 × 2` grid is well formed for a positive bound. -/
private theorem grid12_wellFormed (B : ℕ) (hB : 0 < B) : WellFormed (grid12 B) := by
  have hlt : ∀ {u v},
      Relation.TransGen (fun a b => (a, b) ∈ [(0, 1)]) u v → u = 0 ∧ v = 1 := by
    intro u v h
    induction h with
    | single h => simpa using h
    | tail _ h ih => simp at h; omega
  refine ⟨⟨⟨by unfold PathWithForbiddenPairs.WellFormed toMustPairs; dsimp only; decide,
    fun v h => by have := hlt h; omega, fun m hm => ?_⟩, by dsimp only; decide,
    fun u v h => by obtain ⟨rfl, rfl⟩ := hlt h; simp, hB⟩,
    1, 2, by decide, by decide, rfl, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, rfl, rfl⟩
  · simp only [toMustPairs, List.map_cons, List.map_nil, List.mem_singleton] at hm
    subst hm
    exact .single (by simp [toMustPairs])
  · simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide, 0, by decide, .inl ⟨by decide, rfl⟩⟩
  · obtain ⟨r, hr, c, hc, ⟨hc1, rfl⟩ | ⟨hr1, rfl⟩⟩ := ha
    · obtain rfl : r = 0 := by omega
      obtain rfl : c = 0 := by omega
      simp
    · omega

/-- The path `0, 1` has weight `5`, within the bound `5`. -/
private theorem grid12_feasible : BusRoutingMinGridFeasible (grid12 5) :=
  ⟨[0, 1], ⟨rfl, rfl, by decide, by decide⟩, by rw [weight_01]⟩

/-- Every path pays the weight `5`, above the bound `4`. -/
private theorem grid12_infeasible : ¬ BusRoutingMinGridFeasible (grid12 4) := by
  rintro ⟨p, hp, hw⟩
  rw [path_eq hp, weight_01] at hw
  exact absurd hw (by decide)

/-- The bound is an upper bound here and a lower bound in BUS ROUTING: with bound `6` the path
is within it, but its weight `5` does not reach it. -/
example :
    BusRoutingMinGridFeasible (grid12 6) ∧ ¬ BusRouting.BusRoutingFeasible (grid12 6) := by
  refine ⟨⟨[0, 1], ⟨rfl, rfl, by decide, by decide⟩, by rw [weight_01]; decide⟩, ?_⟩
  rintro ⟨p, hp, hw⟩
  rw [path_eq hp, weight_01] at hw
  exact absurd hw (by decide)

/-- The decision problem accepts the grid with bound `5`. -/
example : busRoutingMinGridDec (bitEncode (grid12 5)) = true := by
  simp [busRoutingMinGridDec, bitDecode_bitEncode, grid12_wellFormed 5 (by decide),
    grid12_feasible]

/-- It rejects the well-formed grid with bound `4`. -/
example : WellFormed (grid12 4) ∧ busRoutingMinGridDec (bitEncode (grid12 4)) = false :=
  ⟨grid12_wellFormed 4 (by decide), by
    simp [busRoutingMinGridDec, bitDecode_bitEncode, grid12_infeasible]⟩

/-- Malformed but feasible: the single arc `0 → 2` on three vertices is no grid, yet its path
meets the bound; the decision problem rejects the instance only through `WellFormed`. -/
example : BusRoutingMinGridFeasible (3, [(0, 2)], 0, 2, [((0, 2), 1)], 1) ∧
    busRoutingMinGridDec
      (bitEncode ((3, [(0, 2)], 0, 2, [((0, 2), 1)], 1) : BusRoutingInstance)) = false := by
  have hw : ¬ WellFormed (3, [(0, 2)], 0, 2, [((0, 2), 1)], 1) := by
    rintro ⟨-, h, w, -, -, hn, harcs, -, -⟩
    obtain ⟨r, -, c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := (harcs (0, 2)).1 (by simp)
    · simp only [Prod.mk.injEq] at he
      generalize r * w = x at he
      omega
    · simp only [Prod.mk.injEq, add_one_mul] at he
      generalize r * w = x at he
      obtain rfl : w = 2 := by omega
      change 3 = h * 2 at hn
      omega
  have h02 : InPathClosure [0, 2] 0 2 := .single (by decide)
  exact ⟨⟨[0, 2], ⟨rfl, rfl, by decide, by decide⟩, by simp [closureWeight, h02]⟩,
    by simp [busRoutingMinGridDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the target is not the southeast corner. -/
example : ¬ WellFormed ((2, [(0, 1)], 0, 0, [((0, 1), 5)], 5) : BusRoutingInstance) := by
  rintro ⟨-, h, w, hh, hw, hn, -, -, ht⟩
  change 2 = h * w at hn
  change 0 = h * w - 1 at ht
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : busRoutingMinGridDec [true] = false := by
  have h : bitDecode (α := BusRoutingInstance) [true] = none := rfl
  simp [busRoutingMinGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid
