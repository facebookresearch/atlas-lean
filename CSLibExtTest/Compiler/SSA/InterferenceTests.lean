/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Compiler.SSA.Interference
import Mathlib.Data.Fin.Basic

/-! # Strict SSA interference examples -/

namespace Cslib.Compiler.SSA

private theorem predecessor_mem {L : Type*} [Quiver L] {a b d : L} (p : Quiver.Path a b)
    (hne : b ≠ a) (hpred : ∀ i, (i ⟶ b) → i = d) : d ∈ p.vertices := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons i _ p e =>
    have h : i = d := hpred i e
    subst d
    exact (Quiver.Path.mem_vertices_cons p e).2 (Or.inl p.end_mem_vertices)

section StraightLine

private def chainEdge (i j : Fin 3) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

local instance : Quiver (Fin 3) where
  Hom i j := PLift (chainEdge i j)

-- false is x, true is y: x at label 0, y := x + 1 at label 1, read y at label 2.
private def chain : Program (Fin 3) Bool where
  cfg := ⟨0⟩
  definition v := if v then 1 else 0
  operandUse v u := u = .ordinary (if v then 2 else 1)
  phi_edge _ _ _ h := by cases h
  used _ := ⟨_, rfl⟩

private theorem chain_strict : chain.IsStrict := by
  intro v u hu
  change u = .ordinary (if v then 2 else 1) at hu
  subst u
  cases v
  · exact fun p => p.start_mem_vertices
  · intro p
    refine predecessor_mem p (by decide) fun i e => ?_
    have he : PLift (chainEdge i 2) := e
    change i = (1 : Fin 3)
    simpa [chainEdge] using he.down

private theorem chain_overlap : chain.Interferes false true := by
  let p : Quiver.Path (0 : Fin 3) 1 := Quiver.Path.nil.cons ⟨by unfold chainEdge; decide⟩
  refine ⟨1, ?_, Or.inl rfl⟩
  refine Or.inr ⟨.ordinary 1, rfl, p, ?_, .nil, ?_⟩
  · change (0 : Fin 3) ∉ ([1] : List (Fin 3))
    decide
  · decide

-- x dies at its use as y is defined. They still interfere at that label, not at live-out.
example : chain.interferenceGraph.Adj false true := ⟨by decide, chain_overlap⟩

-- In the non-simultaneous example, only the earlier definition can dominate the later one.
example : chain.cfg.Dominates (chain.definition false) (chain.definition true) ∧
    ¬ chain.cfg.Dominates (chain.definition true) (chain.definition false) := by
  have hnot : ¬ chain.cfg.Dominates (chain.definition true) (chain.definition false) := by
    intro h
    exact (by decide : (1 : Fin 3) ∉ (Quiver.Path.nil : Quiver.Path (0 : Fin 3) 0).vertices)
      (h .nil)
  exact ⟨(chain.comparable_definitions_of_interferes chain_strict chain_overlap).resolve_right hnot,
    hnot⟩

end StraightLine

section Diamond

private def diamondEdge (i j : Fin 4) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 3)

local instance : Quiver (Fin 4) where
  Hom i j := PLift (diamondEdge i j)

private def diamond : Program (Fin 4) Bool where
  cfg := ⟨0⟩
  definition v := if v then 2 else 1
  operandUse v u := u = .phi (if v then 2 else 1) 3
  phi_edge v _ _ h := by
    cases h
    cases v <;> exact ⟨⟨by unfold diamondEdge; decide⟩⟩
  used _ := ⟨_, rfl⟩

private theorem diamond_strict : diamond.IsStrict := by
  intro v u h
  change u = .phi (if v then 2 else 1) 3 at h
  subst u
  exact diamond.cfg.dominates_self (diamond.definition v)

private def left : Quiver.Path (0 : Fin 4) 1 :=
  Quiver.Path.nil.cons ⟨by unfold diamondEdge; decide⟩

private def right : Quiver.Path (0 : Fin 4) 2 :=
  Quiver.Path.nil.cons ⟨by unfold diamondEdge; decide⟩

private def rightToMerge : Quiver.Path (0 : Fin 4) 3 :=
  right.cons ⟨by unfold diamondEdge; decide⟩

-- The branches' two φ operands are used at different predecessors, not both at the merge.
example : diamond.IsStrict ∧ ¬ diamond.LiveAt false 3 ∧ ¬ diamond.Interferes false true := by
  refine ⟨diamond_strict, ?_, ?_⟩
  · intro h
    exact (by decide : (1 : Fin 4) ∉ rightToMerge.vertices)
      (diamond.definition_dominates_of_liveAt diamond_strict h rightToMerge)
  · intro hi
    rcases diamond.comparable_definitions_of_interferes diamond_strict hi with hd | hd
    · exact (by decide : (1 : Fin 4) ∉ right.vertices) (hd right)
    · exact (by decide : (2 : Fin 4) ∉ left.vertices) (hd left)

end Diamond

section Loop

private def loopEdge (i j : Fin 4) : Prop :=
  ((i = 0 ∨ i = 2) ∧ j = 1) ∨ (i = 1 ∧ (j = 2 ∨ j = 3))

local instance : Quiver (Fin 4) where
  Hom i j := PLift (loopEdge i j)

private def loop : Program (Fin 4) Unit where
  cfg := ⟨0⟩
  definition _ := 1
  operandUse _ u := u = .ordinary 3
  phi_edge _ _ _ h := by cases h
  used _ := ⟨_, rfl⟩

-- The walk 1 → 2 → 1 → 3 does not make the old value live at 2: it crosses the definition again.
example : loop.LiveAt () 1 ∧ ¬ loop.LiveAt () 2 := by
  refine ⟨Or.inl rfl, ?_⟩
  intro h
  rcases h with he | ⟨u, hu, _, _, q, hq⟩
  · exact (by decide : (2 : Fin 4) ≠ 1) he
  · change u = .ordinary 3 at hu
    subst u
    apply hq
    refine predecessor_mem q (by decide) fun i e => ?_
    have hh : PLift (loopEdge i 3) := e
    change i = (1 : Fin 4)
    simpa [loopEdge] using hh.down

-- Despite that loop, the reachable read itself is live, with a zero-length final segment.
example : loop.LiveAt () 3 := by
  have hstrict : loop.IsStrict := by
    intro v u hu
    change u = .ordinary 3 at hu
    subst u
    intro p
    refine predecessor_mem p (by decide) fun i e => ?_
    have he : PLift (loopEdge i 3) := e
    change i = (1 : Fin 4)
    simpa [loopEdge] using he.down
  have p : Quiver.Path (0 : Fin 4) 1 := Quiver.Path.nil.cons ⟨by unfold loopEdge; decide⟩
  exact loop.liveAt_use hstrict (u := .ordinary 3) rfl ⟨p.cons ⟨by unfold loopEdge; decide⟩⟩

end Loop

section Simultaneous

local instance : Quiver Unit where
  Hom _ _ := Empty

private def parallelDefs : Program Unit Bool where
  cfg := ⟨()⟩
  definition _ := ()
  operandUse _ u := u = .ordinary ()
  phi_edge _ _ _ h := by cases h
  used _ := ⟨_, rfl⟩

-- Two distinct variables can interfere at the same definition label. No self-loop is added.
example : parallelDefs.interferenceGraph.Adj true false ∧
    ¬ parallelDefs.interferenceGraph.Adj true true :=
  ⟨⟨by decide, (), Or.inl rfl, Or.inl rfl⟩, fun h => h.1 rfl⟩

end Simultaneous
end Cslib.Compiler.SSA
