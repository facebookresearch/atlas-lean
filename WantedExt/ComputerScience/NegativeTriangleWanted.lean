/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Negative triangles in tripartite weighted graphs

A weighted tripartite graph with parts `I`, `J`, `K` is given by three matrices
`A : I × K → ℤ ∪ {⊤}`, `B : K × J → ℤ ∪ {⊤}` and `C : I × J → ℤ ∪ {⊤}`, where `⊤`
means the edge is absent. A triple `(i, j, k)` is a negative triangle when
`A i k + B k j + C i j < 0`. Negative triangle detection asks whether a negative
triangle exists; all-pairs negative triangles (APNT) asks, for every pair
`(i, j)`, whether some `k` forms a negative triangle with them.

## References

* V. Vassilevska Williams and R. Williams, *Subcubic Equivalences Between Path,
  Matrix, and Triangle Problems*, Journal of the ACM 65(5), 2018.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.NegativeTriangle

/-- Cycle weights for a candidate negative triangle: the three given edge weights on
the directed 3-cycle `(0, 1), (1, 2), (2, 0)` of `Fin 3`, and `⊤` elsewhere. -/
def triangleWeight (a b c : WithTop ℤ) (u v : Fin 3) : WithTop ℤ :=
  if u = 0 ∧ v = 1 then a
  else if u = 1 ∧ v = 2 then b
  else if u = 2 ∧ v = 0 then c
  else ⊤

/-- **Negative triangle in a weighted tripartite graph.** For edge-weight matrices `A`, `B`,
and `C` indexed by `I × K`, `K × J`, and `I × J` with entries in `ℤ ∪ {⊤}` (where `⊤`
marks an absent edge), `IsNegativeTriangle A B C i j k` holds exactly when the three edges
selected by `(i, j, k)` form a negative three-edge cycle, that is, when
`A i k + B k j + C i j < 0`. An entry of `⊤` makes the sum `⊤` and rules out the triangle.
No finiteness or size assumptions on `I`, `J`, `K` are needed.

V. Vassilevska Williams and R. Williams, *Subcubic Equivalences Between Path, Matrix, and
Triangle Problems*, Journal of the ACM 65(5), 2018. -/
def IsNegativeTriangle {I J K : Type*} (A : Matrix I K (WithTop ℤ))
    (B : Matrix K J (WithTop ℤ)) (C : Matrix I J (WithTop ℤ))
    (i : I) (j : J) (k : K) : Prop :=
  FloydWarshall.IsNegativeCycle (triangleWeight (A i k) (B k j) (C i j)) [0, 1, 2, 0]

/-- **Negative triangle detection.** The instance given by the three edge matrices contains a
negative triangle when some `i : I`, `j : J`, and `k : K` form one. If any part is empty,
the predicate is false.

V. Vassilevska Williams and R. Williams, *Subcubic Equivalences Between Path, Matrix, and
Triangle Problems*, Journal of the ACM 65(5), 2018. -/
def HasNegativeTriangle {I J K : Type*} (A : Matrix I K (WithTop ℤ))
    (B : Matrix K J (WithTop ℤ)) (C : Matrix I J (WithTop ℤ)) : Prop :=
  ∃ i j k, IsNegativeTriangle A B C i j k

/-- **All-pairs negative triangles (APNT).** For edge-weight matrices `A`, `B`, and `C`
indexed by `I × K`, `K × J`, and `I × J` with entries in `ℤ ∪ {⊤}`, the all-pairs output is
the set of pairs `(i, j)` for which some `k : K` forms a negative triangle with `i` and `j`.

V. Vassilevska Williams and R. Williams, *Subcubic Equivalences Between Path, Matrix, and
Triangle Problems*, Journal of the ACM 65(5), 2018. -/
def_wanted allPairsNegativeTriangles {I J K : Type*} (A : Matrix I K (WithTop ℤ))
    (B : Matrix K J (WithTop ℤ)) (C : Matrix I J (WithTop ℤ)) :
    {S : Set (I × J) //
      ∀ (i : I) (j : J), (i, j) ∈ S ↔ ∃ k, IsNegativeTriangle A B C i j k}

end Cslib.Algorithms.Lean.NegativeTriangle
