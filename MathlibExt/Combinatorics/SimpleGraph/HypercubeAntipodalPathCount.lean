/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal

/-!
# Self-avoiding paths between opposite hypercube corners

We count all simple paths from the all-false corner to the all-true corner in the hypercube.
-/

@[expose] public section

namespace SimpleGraph

/-- The number of self-avoiding paths of any length in the `n`-dimensional hypercube from the
all-false vertex to the all-true vertex. A self-avoiding path is a `SimpleGraph.Path`, so no vertex
can occur twice. In dimension zero this counts the single trivial path. -/
def hypercubeAntipodalPathCount (n : ℕ) : ℕ := by
  letI : DecidableRel (hypercubeGraph n).Adj := fun x y =>
    decidable_of_iff (∃ i, x i ≠ y i ∧ ∀ j, x j ≠ y j → j = i) (hypercubeGraph_adj n x y).symm
  exact Fintype.card ((hypercubeGraph n).Path (fun _ => false) (fun _ => true))

end SimpleGraph
