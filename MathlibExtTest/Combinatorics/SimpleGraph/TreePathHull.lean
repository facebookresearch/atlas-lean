/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TreePathHull
import Mathlib.Combinatorics.SimpleGraph.Star
import Batteries.Tactic.Lint

/-! # Empty and two-leaf hulls in a star -/

namespace SimpleGraph

private abbrev G := starGraph (3 : Fin 4)
private def leaves : Bool → Fin 4 := fun b => if b then 1 else 0

example : G.pathHull (fun i : Empty => nomatch i) = ∅ := by
  ext v
  constructor
  · rintro ⟨i, -⟩; exact i.elim
  · exact False.elim

-- The center is internal to the path between two different leaves.
example : (3 : Fin 4) ∈ G.pathHull leaves := by
  let p : G.Walk (leaves false) (leaves true) :=
    .cons (v := 3) (by decide) (.cons (by decide) .nil)
  refine ⟨false, true, ((isTree_starGraph _).mem_support_iff_dist_add p ?_).mp ?_⟩
  · rw [Walk.isPath_def]; decide +revert
  · simp [p]

example : (G.induce (G.pathHull leaves)).IsTree := (isTree_starGraph _).induce_pathHull _

#print axioms IsTree.two_le_degree_pathHull_of_not_marked
#lint only unusedArguments in MathlibExt.Combinatorics.SimpleGraph.TreePathHull

end SimpleGraph
