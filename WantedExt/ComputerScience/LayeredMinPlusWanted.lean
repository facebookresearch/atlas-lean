/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.LayeredMinPlus

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matrix

open FloydWarshall

/-- For arbitrary square min-plus matrices over the integers with infinity, `layeredWeight A B`
has three layers of `n` vertices. Only edges from layer 0 to layer 1 and from layer 1 to layer 2
occur, with weights from `A` and `B` respectively; infinite weights denote absent edges.
Every closed weighted path has at most one vertex, so the graph is acyclic and has no negative
cycles. The unrestricted distance from `(0, i)` to `(2, k)` is `(A * B) i k`, the minimum of
`A i j + B j k` over `j` in the min-plus interpretation. Full stage `3 * n` permits every
intermediate vertex, including repeated vertices. Unreachable pairs have infinite distance.
Thus the product is recovered from all-pairs shortest distances on exactly `3 * n` vertices.
No positivity or nonemptiness assumption is needed.

Sources: V. Vassilevska Williams and R. Williams, "Subcubic Equivalences Between Path, Matrix,
and Triangle Problems", Journal of the ACM 65(5), 2018, proof of Theorem 5.1 (the directed
analogue); T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms",
3rd ed., MIT Press, 2009, §25.1, equations (25.2)–(25.3). -/
public theorem_wanted layeredMinPlus_shortestDistances {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop Int))) :
    Fintype.card (Fin (3 * n)) = 3 * n ∧
    (∀ (v : Fin (3 * n)) (p : List (Fin (3 * n))),
      IsWeightedPath (layeredWeight A B) v v p → p.length ≤ 1) ∧
    (∀ p : List (Fin (3 * n)), ¬IsNegativeCycle (layeredWeight A B) p) ∧
    ∀ i k : Fin n, IsStageShortestPathWeight (layeredWeight A B) (3 * n)
      (finProdFinEquiv (0, i)) (finProdFinEquiv (2, k)) (MinTropical.untrop ((A * B) i k))

end Cslib.Algorithms.Lean.Matrix
