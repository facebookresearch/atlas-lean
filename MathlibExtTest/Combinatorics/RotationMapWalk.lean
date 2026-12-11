/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapWalk
public import MathlibExtTest.Combinatorics.RotationMap

@[expose] public section

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExtTest.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.RotationMapWalk

/-- Walking forward three times on the `5`-cycle from `0` reaches `3`. -/
example : cycle5.walkEnd 0 [false, false, false] = 3 := by decide

/-- The reverse labels of that walk lead back from `3` to `0`. -/
example : cycle5.walkBack 0 [false, false, false] = [true, true, true] := by decide

example : cycle5.walkEnd 3 (cycle5.walkBack 0 [false, false, false]) = 0 := by
  have := cycle5.walkEnd_walkBack 0 [false, false, false]
  rwa [show cycle5.walkEnd 0 [false, false, false] = 3 by decide] at this

/-- Every vertex of the `5`-cycle is reachable from `0`, and reachability is symmetric. -/
example (v : Fin 5) : cycle5.Reachable v 0 :=
  Reachable.symm ⟨List.replicate v.val false, by revert v; decide⟩

/-- The whole vertex set is closed, and the restriction to a reachability class is connected. -/
theorem cycle5_isClosed_univ : cycle5.IsClosed Set.univ := fun _ _ _ => trivial

example (a b : {v : Fin 5 | cycle5.Reachable 0 v}) :
    (cycle5.restrict _ (cycle5.isClosed_setOf_reachable 0)).Reachable a b :=
  reachable_restrict_setOf_reachable _ _ a b

/-- A walk of length `2` in the square of the `5`-cycle projects to a walk of length `4`. -/
example : ∃ ms : List Bool, ms.length = 4 ∧
    cycle5.walkEnd 0 ms = cycle5.square.walkEnd 0 [(false, false), (false, false)] := by
  obtain ⟨ms, h1, h2⟩ :=
    cycle5.exists_walkEnd_of_square (u := 0) (ls := [(false, false), (false, false)]) rfl
  exact ⟨ms, h1, h2⟩

/-- The `(N, D, λ)` property transports along a renaming of the vertices. -/
example : (cycle5.mapVertices (Equiv.refl _)).IsNDLambdaGraph 1 :=
  (isNDLambdaGraph_one cycle5).mapVertices _

/-- Squaring the restriction to the whole vertex set. -/
example : (cycle5.square.restrict Set.univ cycle5_isClosed_univ.square).IsNDLambdaGraph (1 ^ 2) :=
  IsNDLambdaGraph.restrict_square (hS := cycle5_isClosed_univ) (isNDLambdaGraph_one _)

end MathlibExtTest.Combinatorics.RotationMapWalk
