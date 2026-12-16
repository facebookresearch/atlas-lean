/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterInputRuns

/-! # Canonical states of the main emitter

Finite stack contents represent unary physical counters and a reverse row accumulator.
The definitions expose the invariants needed by the vertex and edge-stream inductions.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open MetaMathlibExt.TM2Program

/-- Vertex-loop state: `i` completed vertices, exact width/budget, and remaining graph input. -/
def vertexState (n i : ℕ) (xs : List Bool) (z : List Bool) : ∀ k, List (Γ k)
  | .X => inputBits xs
  | .N => cnt true n
  | .Nr => cnt true (n - i)
  | .W => cnt true (3 * n + 1)
  | .Vb => cnt true (3 * i)
  | .Kb => cnt true (4 * n)
  | .Z => z
  | _ => []

/-- Edge-stream state: all vertices completed, unary endpoint counters and reverse row output. -/
def edgeState (n budget u v : ℕ) (xs : List Bool) (z : List Bool) : ∀ k, List (Γ k)
  | .X => inputBits xs
  | .N => cnt true n
  | .Nr => []
  | .W => cnt true (3 * n + 1)
  | .Vb => cnt true (3 * n)
  | .Kb => cnt true budget
  | .U => cnt true u
  | .Ub => cnt true (3 * u)
  | .V => cnt true v
  | .Vbe => cnt true (3 * v)
  | .Z => z
  | _ => []

-- Delimiter parsing produces the exact first vertex-loop state.
theorem vertexStart_eq (n : ℕ) (xs : List Bool) :
    vertexStart n xs = vertexState n 0 xs [] := by
  funext k
  cases k <;> simp [vertexStart, prefixState, vertexState, inputBits]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
