/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorGadget

/-! # Finite fragment-printing patterns

The vertex and edge gadgets have fixed tables of twelve and nine fragments. Their endpoints
are a unary base counter plus an offset at most three; no natural-number endpoint is stored
in a control label. These tables are the actual constraints of the existing pure reduction.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

/-- The finite origin choices for the endpoint base counters. -/
inductive Origin | zero | vertex | edgeLeft | edgeRight
  deriving DecidableEq

instance : Fintype Origin := ⟨{.zero, .vertex, .edgeLeft, .edgeRight}, by
  intro o
  cases o <;> simp⟩

/-- One of the two endpoint counters being prepared. -/
inductive Side | left | right
  deriving DecidableEq

instance : Fintype Side := ⟨{.left, .right}, by intro s; cases s <;> simp⟩

/-- A finite endpoint descriptor: one base-counter origin and an offset from zero to three. -/
structure Endpoint where
  origin : Origin
  offset : Fin 4
  deriving DecidableEq

/-- The finite fragment patterns, preserving each gadget's exact row order and repetitions. -/
inductive Pattern | vertex (index : Fin 12) | edge (index : Fin 9)
  deriving DecidableEq

instance : Fintype Pattern :=
  ⟨Finset.univ.image Pattern.vertex ∪ Finset.univ.image Pattern.edge, by
    intro p
    cases p <;> simp⟩

/-- The two static endpoint descriptors of each fragment pattern. -/
def Pattern.endpoint : Pattern → Side → Endpoint
  | .vertex i, .left =>
      if i.val < 6 then ⟨.zero, 0⟩ else
        if i.val < 10 then ⟨.vertex, 1⟩ else ⟨.vertex, 2⟩
  | .vertex i, .right =>
      if hi : i.val < 6 then ⟨.vertex, ⟨i.val / 2 + 1, by omega⟩⟩ else
        if i.val < 8 then ⟨.vertex, 2⟩ else ⟨.vertex, 3⟩
  | .edge i, .left =>
      if i.val < 6 then ⟨.zero, 0⟩ else
        ⟨.edgeLeft, ⟨i.val - 5, by omega⟩⟩
  | .edge i, .right =>
      if hi : i.val < 3 then ⟨.edgeLeft, ⟨i.val + 1, by omega⟩⟩ else
        if hi' : i.val < 6 then ⟨.edgeRight, ⟨i.val - 2, by omega⟩⟩ else
          ⟨.edgeRight, ⟨i.val - 5, by omega⟩⟩

/-- The first six fragments of either gadget impose equality; the remaining fragments inequality. -/
def Pattern.same : Pattern → Bool
  | .vertex i => decide (i.val < 6)
  | .edge i => decide (i.val < 6)

/-- The next pattern within the same gadget, or the end of its fixed fragment table. -/
def Pattern.next : Pattern → Option Pattern
  | .vertex i => if hi : i.val + 1 < 12 then some (.vertex ⟨i.val + 1, hi⟩) else none
  | .edge i => if hi : i.val + 1 < 9 then some (.edge ⟨i.val + 1, hi⟩) else none

/-- The actual unit constraint of a pattern, evaluated at the current unary base counters. -/
def Pattern.constraint (p : Pattern) (base : Origin → ℕ) : PhaseConstraint :=
  ⟨base (p.endpoint .left).origin + (p.endpoint .left).offset.val,
    base (p.endpoint .right).origin + (p.endpoint .right).offset.val, p.same⟩

/-- Base-counter values during the vertex gadget of vertex `v`. -/
def vertexBase (v : ℕ) : Origin → ℕ
  | .vertex => 3 * v
  | _ => 0

/-- Base-counter values during the edge gadget of `(u,v)`. -/
def edgeBase (u v : ℕ) : Origin → ℕ
  | .edgeLeft => 3 * u
  | .edgeRight => 3 * v
  | _ => 0

-- The static vertex table is exactly the twelve constraints of the pure gadget.
theorem vertex_patterns_eq (v : ℕ) :
    (List.finRange 12).map (fun i => (Pattern.vertex i).constraint (vertexBase v)) =
      vertexConstraints v := by
  simp [List.finRange, Pattern.constraint, Pattern.endpoint, Pattern.same, vertexBase,
    vertexConstraints, site]

-- The static edge table is exactly the nine constraints of the pure gadget.
theorem edge_patterns_eq (u v : ℕ) :
    (List.finRange 9).map (fun i => (Pattern.edge i).constraint (edgeBase u v)) =
      edgeConstraints (u, v) := by
  simp [List.finRange, Pattern.constraint, Pattern.endpoint, Pattern.same, edgeBase,
    edgeConstraints, site]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
