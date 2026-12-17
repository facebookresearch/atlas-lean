/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Hastad
import CSLibExt.Complexity.Hastad.CSPGame
import CSLibExt.Complexity.Hastad.Game.Basic
import CSLibExt.Complexity.Hastad.Polytime

namespace Cslib.Complexity.Hastad.Tests

open Cslib.Complexity.PCPTheorem
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.Hastad

-- Exact signature of Håstad's theorem.
example :
    MetaMathlibExt.ComplexityTheory.P ≠ MetaMathlibExt.ComplexityTheory.NP →
      ∀ ε : ℚ, 0 < ε → ¬ ∃ A : List Bool → List Bool,
        IsPolyTime A ∧ ∀ x, (A x).length = x.length ∧
          hastadVal x (A x) ≥ (7 / 8 + ε) * hastadOpt x :=
  hastad_max3sat_inapproximability

-- The reduction is polynomial-time for every choice of parameters.
example (P : Params) : IsPolyTime (hastadInstance P) := isPolyTime_hastadInstance P

-- Sizes of the padding game and of its folded tables.
example : (IGame.padGame 5).LA = 5 := rfl
example : blkB (IGame.padGame 3) = 4 := rfl
example : blkA (IGame.padGame 3) = 1 := rfl

/-- A two-variable system with the single constraint `x₀ = x₁`. -/
def eqCSP : RawCSP16 := ⟨2, [⟨0, 1, fun a b => decide (a = b)⟩]⟩

-- Its constraint–variable game has two edges, one per endpoint, and is satisfiable.
example : (cspGame eqCSP).edges.length = 2 := by
  rw [cspGame_edges_length]
  rfl

example : (cspGame eqCSP).Satisfiable :=
  cspGame_satisfiable _ ⟨fun _ => 0, rfl⟩

-- A constraint with no satisfying pair is repaired into the unsatisfiable self-loop `x₀ ≠ x₀`.
example : (fixEdge ⟨0, 1, fun _ _ => false⟩).v = 0 := by decide

-- A satisfiable constraint is kept.
example : (fixEdge ⟨0, 1, fun a b => decide (a = b)⟩).v = 1 := by decide

-- Powers of a satisfiable well-formed game stay satisfiable.
example (k : ℕ) : ((cspGame eqCSP).pow k).Satisfiable :=
  IGame.pow_satisfiable _ (cspGame_wellFormed _ (by simp [RawCSP16.WellFormed, eqCSP]))
    (cspGame_satisfiable _ ⟨fun _ => 0, rfl⟩) k

end Cslib.Complexity.Hastad.Tests
