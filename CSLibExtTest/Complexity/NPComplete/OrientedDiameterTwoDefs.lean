/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientedDiameterTwoDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OrientedDiameterTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.OrientedDiameter (Graph ReachWithin)
open Cslib.Complexity.Karp (edgeGraph)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OrientedDiameter.OrientedDiameterInstance) :
    orientedDiameterTwoDec (bitEncode i) = true ↔ WellFormed i ∧ OrientedDiameter.OrientedDiameterFeasible i := by
  simp [orientedDiameterTwoDec, bitDecode_bitEncode]

/-- `v` is reachable from `u` along at most two arcs when `u = v`, `u → v`, or `u → w → v`. -/
private theorem reachWithin_two {n : ℕ} (D : Digraph (Fin n)) (u v : Fin n)
    (h : u = v ∨ D.Adj u v ∨ ∃ w, D.Adj u w ∧ D.Adj w v) : ReachWithin D 2 u v := by
  rcases h with rfl | h | ⟨w, h1, h2⟩
  · exact ⟨fun _ => u, rfl, rfl, fun _ => Or.inl rfl⟩
  · refine ⟨fun t => if t = 0 then u else v, rfl, rfl, fun t => ?_⟩
    fin_cases t
    · exact Or.inr h
    · exact Or.inl rfl
  · refine ⟨fun t => if t = 0 then u else if t = 1 then w else v, rfl, rfl, fun t => ?_⟩
    fin_cases t
    · exact Or.inr h1
    · exact Or.inr h2

/-- From a vertex with no outgoing arc only that vertex is reachable. -/
private theorem reachWithin_stuck {n K : ℕ} (D : Digraph (Fin n)) (x v : Fin n)
    (hx : ∀ y, ¬ D.Adj x y) (h : ReachWithin D K x v) : v = x := by
  obtain ⟨p, h0, hl, hstep⟩ := h
  have key : ∀ t : Fin (K + 1), p t = x := by
    intro t
    induction t using Fin.induction with
    | zero => exact h0
    | succ t ih =>
      rcases hstep t with h | h
      · rw [← h, ih]
      · rw [ih] at h
        exact absurd h (hx _)
  rw [← hl, key]

/-- In an orientation of the single edge `0 - 1`, the head of the one arc has no outgoing
arc. -/
private theorem edge_head_stuck {K : ℕ} (D : Digraph (Fin 2))
    (hD : (Graph ((2, [(0, 1)], K) : OrientedDiameter.OrientedDiameterInstance)).IsOrientation
      D.Adj) (x y : Fin 2) (hxy : D.Adj x y) (z : Fin 2) : ¬ D.Adj y z := by
  intro hyz
  have h1 := hD.1 _ _ hxy
  have h2 := hD.1 _ _ hyz
  have hxz : x = z := by
    revert h1 h2
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [Graph, edgeGraph]
  subst hxz
  rcases hD.2 x y h1 with ⟨-, h⟩ | ⟨-, h⟩
  · exact h hyz
  · exact h hxy

/-- The digraph with no arc. -/
private def noArcs (n : ℕ) : Digraph (Fin n) := ⟨fun _ _ => False⟩

/-- The digraph with no arc orients the graph with no edge. -/
private theorem noArcs_orientation (n K : ℕ) :
    (Graph ((n, [], K) : OrientedDiameter.OrientedDiameterInstance)).IsOrientation
      (noArcs n).Adj :=
  ⟨fun _ _ h => h.elim, fun _ _ h => by simp [Graph, edgeGraph] at h⟩

/-- The cyclic orientation `0 → 1 → 2 → 0`. -/
private def cyc : Digraph (Fin 3) := ⟨fun u v => (v : ℕ) = ((u : ℕ) + 1) % 3⟩

/-- The cyclic orientation orients the triangle. -/
private theorem cyc_orientation (K : ℕ) : (Graph ((3, [(0, 1), (1, 2), (2, 0)], K) :
    OrientedDiameter.OrientedDiameterInstance)).IsOrientation cyc.Adj := by
  refine ⟨fun u v h => ?_, fun u v h => ?_⟩ <;>
  · revert h
    fin_cases u <;> fin_cases v <;> simp [cyc, Graph, edgeGraph]

/-- In the cyclic orientation every vertex reaches every vertex in at most two steps. -/
private theorem cyc_reach (u v : Fin 3) : ReachWithin cyc 2 u v := by
  have key : ∀ u v : Fin 3, u = v ∨ (v : ℕ) = ((u : ℕ) + 1) % 3 ∨
      ∃ w : Fin 3, (w : ℕ) = ((u : ℕ) + 1) % 3 ∧ (v : ℕ) = ((w : ℕ) + 1) % 3 := by decide
  exact reachWithin_two cyc u v (key u v)

/-- An orientation of the single edge has one arc, so its head reaches only itself. -/
private theorem edge_not_feasible (K : ℕ) : ¬ OrientedDiameter.OrientedDiameterFeasible
    ((2, [(0, 1)], K) : OrientedDiameter.OrientedDiameterInstance) := by
  rintro ⟨D, hD, hreach⟩
  rcases hD.2 0 1 (by simp [Graph, edgeGraph]) with ⟨h01, -⟩ | ⟨h10, -⟩
  · exact absurd (congrArg Fin.val
      (reachWithin_stuck D 1 0 (edge_head_stuck D hD 0 1 h01) (hreach 1 0))) (by simp)
  · exact absurd (congrArg Fin.val
      (reachWithin_stuck D 0 1 (edge_head_stuck D hD 1 0 h10) (hreach 0 1))) (by simp)

/-- The decision problem accepts the triangle with `K = 2`: the cyclic orientation has
diameter `2`. -/
example : orientedDiameterTwoDec (bitEncode ((3, [(0, 1), (1, 2), (2, 0)], 2) :
    OrientedDiameter.OrientedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold OrientedDiameter.WellFormed; decide, rfl⟩,
    cyc, cyc_orientation 2, cyc_reach⟩

/-- It rejects the single edge with `K = 2`, a well-formed instance: one orientation of a bridge
is never strongly connected. -/
example : WellFormed ((2, [(0, 1)], 2) : OrientedDiameter.OrientedDiameterInstance) ∧
    orientedDiameterTwoDec
      (bitEncode ((2, [(0, 1)], 2) : OrientedDiameter.OrientedDiameterInstance)) = false :=
  ⟨⟨by unfold OrientedDiameter.WellFormed; decide, rfl⟩, by
    simp [orientedDiameterTwoDec, bitDecode_bitEncode, edge_not_feasible]⟩

/-- It rejects one vertex with `K = 1`: the vertex reaches itself and the parent instance is
well formed, so only the requirement `K = 2` rejects it. -/
example : OrientedDiameter.WellFormed ((1, [], 1) : OrientedDiameter.OrientedDiameterInstance) ∧
    OrientedDiameter.OrientedDiameterFeasible
      ((1, [], 1) : OrientedDiameter.OrientedDiameterInstance) ∧
    orientedDiameterTwoDec (bitEncode ((1, [], 1) :
      OrientedDiameter.OrientedDiameterInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 1) : OrientedDiameter.OrientedDiameterInstance) := fun h =>
    absurd h.2 (by decide)
  exact ⟨by unfold OrientedDiameter.WellFormed; decide, ⟨noArcs 1, noArcs_orientation 1 1,
    fun u v => ⟨fun _ => u, rfl, Subsingleton.elim _ _, fun _ => Or.inl rfl⟩⟩, by
    simp [orientedDiameterTwoDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : orientedDiameterTwoDec [true] = false := by
  have h : bitDecode (α := OrientedDiameter.OrientedDiameterInstance) [true] = none := rfl
  simp [orientedDiameterTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.OrientedDiameterTwo
