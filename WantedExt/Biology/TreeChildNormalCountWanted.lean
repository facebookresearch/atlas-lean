/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeChildNormalCount
public import WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

/-! # Fixed-reticulation asymptotics for tree-child and normal networks -/

@[expose] public section

namespace WantedExt.Biology.TreeChildNormalCountWanted

open GeneralPhylogeneticNetworkCountWanted Domains.Biology.Phylogenetics.TreeChildNormalCount
open Asymptotics Filter

/-- An edge-multiplicity matrix on `n` named vertices is **normal** if every non-leaf has a
child of indegree one and no arc from `u` to `v` also admits a directed path of length at
least two from `u` to `v`. For the rooted binary networks being counted, acyclicity makes a
nonempty path to a parent of `v`, followed by the last arc to `v`, such an alternative path.

Sources: Fuchs, Gittenberger and Mansouri, *Counting Phylogenetic Networks with Few
Reticulation Vertices: Tree-Child and Normal Networks*, §1, https://arxiv.org/abs/1803.11325. -/
def Normal {n : ℕ} (M : NetworkMatrix n) : Prop :=
  TreeChild M ∧ ∀ u v, M u v ≠ 0 →
    ¬ ∃ w, Relation.TransGen (fun a b => M a b ≠ 0) u w ∧ M w v ≠ 0

/-- **Tree-child and normal networks with a fixed number of reticulations.** For each fixed
`k ≥ 1`, count finite connected rooted binary acyclic networks with `k` reticulations. The
root has outdegree two, a tree vertex has degrees (1,2), a reticulation has degrees (2,1),
and a leaf has degrees (1,0). In a tree-child network every non-leaf has a child of indegree
one; a normal network is tree-child and has no shortcut arc. A vertex labelling distinguishes
all `n` vertices, including the root. A leaf labelling distinguishes only the `ℓ` leaves:
networks are counted up to isomorphism fixing all leaf labels.

For both classes the vertex count is asymptotic to
`c_k (1 - (-1)^n) (√2/e)^n n^(n+2k-1)`, and the leaf count is asymptotic to
`2^(3k-1) c_k (2/e)^ℓ ℓ^(ℓ+2k-1)`, with `c_k = √2/(4^k k!)`, so the first three
constants are `√2/4`, `√2/32` and `√2/384`. Equivalence is relative to the comparison
function, not a ratio at even vertex counts, where the comparison vanishes. Thus within
either labelling convention almost all tree-child networks of the admissible sizes are normal.

Sources: Fuchs, Gittenberger and Mansouri, *Counting Phylogenetic Networks with Few
Reticulation Vertices: Tree-Child and Normal Networks*, Theorems 1–3 and Corollary 1,
Australas. J. Combin. 73 (2019), 385–423, https://arxiv.org/abs/1803.11325. The closed
form for the coefficient is from Fuchs, Huang and Yu, *Counting Phylogenetic Networks with
Few Reticulation Vertices: A Second Approach*, Theorem 1, Corollary 2 and Remark 1,
Discrete Appl. Math. 320 (2022), 140–149, https://arxiv.org/abs/2104.07842. Its extra
unlabelled unary root corresponds to adjoining a stem above the binary root. -/
public theorem_wanted fixedReticulationCounts_isEquivalent (k : ℕ) : 1 ≤ k →
    ((fun n => (vertexCount k n Normal : ℝ)) ~[atTop] vertexScale k (vertexConstant k)) ∧
    ((fun n => (vertexCount k n TreeChild : ℝ)) ~[atTop] vertexScale k (vertexConstant k)) ∧
    ((fun ℓ => (leafCount k ℓ Normal : ℝ)) ~[atTop] leafScale k (vertexConstant k)) ∧
    ((fun ℓ => (leafCount k ℓ TreeChild : ℝ)) ~[atTop] leafScale k (vertexConstant k))

end WantedExt.Biology.TreeChildNormalCountWanted
