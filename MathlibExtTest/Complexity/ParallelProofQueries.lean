/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.ParallelProofQueries

open ComplexityTheory.TupleProof Finset

-- The three columns read left, right, and left again. Two tapes swap the roles of the bits.
private def query (r : Bool) : Fin 3 → Bool := ![r, !r, r]
private def parityTest (r : Bool) (v : Fin 3 → Bool) := (v 0 == v 2) && (v 1 == r)
private def honest (u : Fin 2 → Bool) : Fin 2 → Bool := u
private def coupled (u : Fin 2 → Bool) : Fin 2 → Bool := fun i ↦ u i != u 0
private def tapes : Fin 2 → Bool := ![false, true]

#guard (transcript query coupled tapes).map (fun c ↦ (c.1 0, c.1 1)) =
  [(false, true), (true, false), (false, true)]
#guard (transcript query coupled tapes).map (fun c ↦ (c.2 0, c.2 1)) =
  [(false, true), (false, true), (false, true)]
#guard accept query parityTest coupled tapes
#guard !(accept query parityTest honest tapes)
#guard ((univ : Finset (Fin 2 → Bool)).filter (fun r ↦ accept query parityTest coupled r)).card = 2
#guard ((univ : Finset (Fin 2 → Bool)).filter (fun r ↦ accept query parityTest honest r)).card = 0
#guard ((univ : Finset (Fin 2 → Bool)).filter
  (fun r ↦ accept query parityTest (fun _ _ ↦ false) r)).card = 1
#guard accept query parityTest (fun _ i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

example : (∃ p : Bool → Bool, ∀ r, parityTest r (fun j ↦ p (query r j)) = true) ↔
    ∃ p : (Fin 2 → Bool) → Fin 2 → Bool, ∀ rs, accept query parityTest p rs = true :=
  perfect_iff (by decide) query parityTest
