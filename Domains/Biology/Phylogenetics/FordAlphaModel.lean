/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Ford's alpha model of random planar trees

Ford's alpha model grows a random rooted binary tree from a cherry by repeatedly choosing an edge,
with weight `1 - α` for a pendant edge and `α` for any other edge, and attaching a new leaf at
its midpoint. This file builds the trees as `PlaneTree ℕ` from a sequence of uniform noise
variables, counts their cherries and pitchforks, and defines the limiting mean and covariance of
Kaur, Choi and Wu.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, [*Distributions of cherries and pitchforks for the
  Ford model*](https://doi.org/10.1016/j.tpb.2022.12.002), Theoretical Population Biology 149
  (2023), 27–38; numbering as in arXiv:2110.02850.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FordAlphaModel

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- **Cherry count of a planar tree.** The number of internal nodes whose two children are
both leaves, that is, of fringe subtrees with exactly two leaves. Cherries contained in
pitchforks are counted.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
def cherryCount : PlaneTree ℕ → ℕ
  | .leaf _ => 0
  | .node (.leaf _) (.leaf _) => 1
  | .node l r => cherryCount l + cherryCount r

/-- **Pitchfork count of a planar tree.** The number of fringe subtrees with exactly three
leaves.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
def pitchforkCount : PlaneTree ℕ → ℕ
  | .leaf _ => 0
  | .node l r =>
      (if Multiset.card (PlaneTree.node l r).leaves = 3 then 1 else 0) + pitchforkCount l +
        pitchforkCount r

/-- **Edge positions in a planar tree.** An edge is either the root edge above the root, or
the edge to the child reached from the root by a path (`false` steps left, `true` steps right). -/
inductive EdgePos where
  | root : EdgePos
  | down : List Bool → EdgePos

/-- **Subtree at a path.** The subtree reached from the root by a path, or `none` if the path
leaves the tree. -/
def childAt : PlaneTree ℕ → List Bool → Option (PlaneTree ℕ)
  | T, [] => some T
  | .leaf _, _ :: _ => none
  | .node l _, false :: rest => childAt l rest
  | .node _ r, true :: rest => childAt r rest

/-- **Edges below a path prefix.** The edge positions strictly below a path prefix, in
depth-first order: the left edge, the edges of the left subtree, the right edge, then the edges
of the right subtree. -/
def allEdgesAux : List Bool → PlaneTree ℕ → List EdgePos
  | _, .leaf _ => []
  | p, .node l r =>
      (.down (p ++ [false]) :: allEdgesAux (p ++ [false]) l) ++
        (.down (p ++ [true]) :: allEdgesAux (p ++ [true]) r)

/-- **Edges of a planar tree.** The root edge first, then the descendant edges in depth-first
order. -/
def allEdges (T : PlaneTree ℕ) : List EdgePos := .root :: allEdgesAux [] T

/-- **Pendant edges.** An edge position is pendant when it leads to a leaf. The root edge, and
positions outside the tree, are not pendant.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
def isPendant (T : PlaneTree ℕ) : EdgePos → Bool
  | .root => false
  | .down p => match childAt T p with
    | some (.leaf _) => true
    | _ => false

/-- **Ford edge weight.** The selection weight of an edge in the Ford model: `1 - α` for a
pendant edge and `α` for any other edge.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
def edgeWeight (pend : Bool) (α : ℝ) : ℝ := if pend then 1 - α else α

/-- **Edge selection by cumulative weight.** Scanning weighted edges from accumulated weight
`c`, the first edge whose cumulative weight strictly exceeds the threshold `t`; the last edge
if none does, and the root edge for the empty list. -/
noncomputable def selectFrom : List (ℝ × EdgePos) → ℝ → ℝ → EdgePos
  | [], _, _ => .root
  | [(_, e)], _, _ => e
  | (w, e) :: rest, c, t => if c + w > t then e else selectFrom rest (c + w) t

/-- **Ford edge selection.** For a tree `T` with `m` leaves and `u ∈ ℝ`, the first edge in
`allEdges T` order whose cumulative Ford weight exceeds `u * (m - α)`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
noncomputable def selectEdge (T : PlaneTree ℕ) (α u : ℝ) : EdgePos :=
  let tot := (Multiset.card T.leaves : ℝ) - α
  selectFrom ((allEdges T).map (fun e => (edgeWeight (isPendant T e) α, e))) 0 (u * tot)

/-- **Attaching a leaf below a path.** Bifurcate the edge to the child at a nonempty path and
attach the new leaf at its midpoint: the child `c` is replaced by an internal node with children
`c` and the new leaf. Invalid paths leave the tree unchanged. -/
def attachDown : PlaneTree ℕ → List Bool → ℕ → PlaneTree ℕ
  | .leaf l, _, _ => .leaf l
  | .node l r, [], _ => .node l r
  | .node l r, false :: rest, lab =>
      match rest with
      | [] => .node (.node l (.leaf lab)) r
      | _ :: _ => .node (attachDown l rest lab) r
  | .node l r, true :: rest, lab =>
      match rest with
      | [] => .node l (.node r (.leaf lab))
      | _ :: _ => .node l (attachDown r rest lab)

/-- **Attaching a leaf to an edge.** Bifurcate the edge at its midpoint and attach the new leaf
there. Bifurcating the root edge plants a new root above the old tree.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
def attach (T : PlaneTree ℕ) : EdgePos → ℕ → PlaneTree ℕ
  | .root, lab => .node T (.leaf lab)
  | .down p, lab => attachDown T p lab

/-- **The initial tree of the Ford model.** The two-leaf tree `T₂`, one cherry with leaves `1`
and `2`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
def initTree : PlaneTree ℕ := .node (.leaf 1) (.leaf 2)

/-- **Ford tree from noise, by steps.** The tree with `k + 2` leaves obtained from `T₂` by `k`
steps, where step `k + 1` bifurcates the edge chosen by `selectEdge` with the uniform `U (k + 2)`
and attaches the leaf `k + 3`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
noncomputable def fordTreeAux {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) :
    ℕ → Ω → PlaneTree ℕ
  | 0, _ => initTree
  | k + 1, ω =>
      attach (fordTreeAux α U k ω)
        (selectEdge (fordTreeAux α U k ω) α (U (k + 2) ω : ℝ)) (k + 3)

/-- **Ford tree sequence from noise.** `Tₙ = fordTreeAux α U (n - 2)` for `n ≥ 2`, and `T₂`
for `n < 2`. The source labels leaves by a random permutation; here the leaf added at step `m`
has label `m`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
noncomputable def fordTree {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval) :
    ℕ → Ω → PlaneTree ℕ
  | 0, _ => initTree
  | 1, _ => initTree
  | n + 2, ω => fordTreeAux α U n ω

/-- **Pitchfork–cherry pair as a vector.** The pair `(a, c)` in
`EuclideanSpace ℝ (Fin 2)`, with the pitchfork coordinate at index `0` and the cherry coordinate
at index `1`. -/
noncomputable def pairVec (a c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, c]

/-- **Joint pitchfork and cherry counts.** The vector `(Aₙ, Cₙ)` of pitchfork and cherry counts
of the Ford tree `Tₙ`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Section 2.1. -/
noncomputable def jointCounts {Ω : Type*} (α : ℝ) (U : ℕ → Ω → unitInterval)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  pairVec (pitchforkCount (fordTree α U n ω) : ℝ)
    (cherryCount (fordTree α U n ω) : ℝ)

/-- **Limiting pitchfork density.** `ν = (1 - α) / (2 * (3 - 2 * α))`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordNu (α : ℝ) : ℝ := (1 - α) / (2 * (3 - 2 * α))

/-- **Limiting cherry density.** `μ = (1 - α) / (3 - 2 * α)`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordMu (α : ℝ) : ℝ := (1 - α) / (3 - 2 * α)

/-- **Limiting mean vector.** The vector `(ν, μ)`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordMean (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pairVec (fordNu α) (fordMu α)

/-- **Limiting pitchfork variance.** `τ² = (1 - α) / ((3 - 2α)² (5 - 4α)) ·
(-24α³ + 96α² - 135α + 69) / (4 (7 - 4α))`, the `(0, 0)` entry of `S`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordTauSq (α : ℝ) : ℝ :=
  (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) *
    ((-24 * α ^ 3 + 96 * α ^ 2 - 135 * α + 69) / (4 * (7 - 4 * α)))

/-- **Limiting pitchfork–cherry covariance.** `ρ = (1 - α) / ((3 - 2α)² (5 - 4α)) ·
(-(2 - α)(1 - 2α) / 2)`, the off-diagonal entry of `S`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordRho (α : ℝ) : ℝ :=
  (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) * (-(2 - α) * (1 - 2 * α) / 2)

/-- **Limiting cherry variance.** `σ² = (1 - α) / ((3 - 2α)² (5 - 4α)) · (2 - α)`, the
`(1, 1)` entry of `S`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordSigSq (α : ℝ) : ℝ :=
  (1 - α) / ((3 - 2 * α) ^ 2 * (5 - 4 * α)) * (2 - α)

/-- **Limiting covariance matrix.** The matrix `S` with entries `τ²`, `ρ` and `σ²`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, Eq. (10). -/
noncomputable def fordCov (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fordTauSq α, fordRho α; fordRho α, fordSigSq α]

end Domains.Biology.Phylogenetics.FordAlphaModel
