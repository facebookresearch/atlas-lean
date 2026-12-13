/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeRootPebbling
meta import CSLibExt.Algorithms.Lean.Graph.TreeRootPebbling

/-! The same total pile size and the same distance weight need not give the same optimum. -/

namespace Cslib.Algorithms.Lean.TreeRootPebbling.Tests

open SimpleGraph

private abbrev star := fromRel (fun a b : Fin 3 => a = 0 ∧ b ≠ 0)
private def splitPiles : Fin 3 → ℕ := ![0,1,1]
private def onePile : Fin 3 → ℕ := ![0,2,0]

-- Independent of the tree solver: when every pile is below two there is no legal first move.
private theorem stuck (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] {moves d}
    (p : replay G splitPiles moves = some d) : d 0 = 0 := by
  cases moves with
  | nil => have eq : splitPiles = d := Option.some.inj p; subst d; decide
  | cons a as =>
    obtain ⟨u,v⟩ := a; have small : ∀ x, splitPiles x < 2 := by decide
    rw [replay,ite_eq_right (fun h => (small u).not_ge h.2)] at p; contradiction

example : ¬ ∃ ms d, replay star splitPiles ms = some d ∧ 1 ≤ d 0 := by
  rintro ⟨ms,d,played,le⟩; rw [stuck star played] at le; omega

private def check : IO Unit := do
  unless solve star 0 splitPiles == some (0,[]) && solve star 0 onePile == some (1,[(1,0)]) do
    throw (IO.userError "two separate ones are not a pair")
  unless solve star 1 onePile == some (2,[]) do throw (IO.userError "reroot at the occupied leaf")
  let start : Fin 3 → ℕ := ![2,0,0]
  unless (replay star start [(0,1)]).map (· 1) == some 1 && solve star 0 start == some (2,[]) do
    throw (IO.userError "an outward move is legal but cannot improve the optimum")
  unless solve (⊥ : SimpleGraph (Fin 1)) 0 (fun _ => 7) == some (7,[]) do
    throw (IO.userError "a singleton keeps its pile")
  unless (solve (⊤ : SimpleGraph (Fin 3)) 0 splitPiles).isNone &&
      (solve (⊥ : SimpleGraph (Fin 3)) 0 splitPiles).isNone do
    throw (IO.userError "cycles and disconnected graphs must not be treated as trees")

#eval check

end Cslib.Algorithms.Lean.TreeRootPebbling.Tests
