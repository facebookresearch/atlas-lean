/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Domains.Biology.Phylogenetics.ZigZagTrails

/-!
# Tree-based networks and the maximal zig-zag trail decomposition

Targets from M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, SIAM J. Discrete Math. 35 (2021) 2490–2516,
doi:10.1137/19m1297403, read in arXiv:1811.05849v4, whose numbering is used (the published
numbering and text were not checked). The decomposition of the arcs of a rooted binary phylogenetic
network into maximal zig-zag trails (Theorem 4.2), the families of subsets of arcs of its
equation (1) and their sizes (equation (3)) are in
`Domains.Biology.Phylogenetics.ZigZagTrails`, with the proofs of the structure theorem and of the
sizes of the families.

* `isTreeBased_iff_not_exists_isWFence`: Corollary 4.6, a network is tree-based if and only if its
  decomposition has no W-fence;
* `isSubdivisionTree_iff_forall_inter_mem_subdivisionFamily`: Theorem 4.8, the sets of arcs of the
  subdivision trees of a tree-based network are the unions of one member of the family of each
  trail;
* `subdivisionTreeCount_eq_finprod_trailCount`: Corollary 5.7, the number of subdivision trees is
  the product of the numbers `α(Z)` over the trails;
* `deviation_eq_ncard_isWFence`: Corollary 5.4, the least number of leaves whose attachment makes
  a network tree-based is the number of its W-fences;
* `not_isMFence_and_isWFence`: a maximal zig-zag trail is not both an M-fence and a W-fence, the
  other half of "of exactly one of four types" (that it is of one of the types is
  `IsMaximalZigZagTrail.isCrown_or_isNFence_or_isMFence_or_isWFence`).

Not stated here: the running times of Hayamizu's Section 5. That the decomposition
(Proposition 5.1), the recognition of tree-based networks (Corollary 5.2), the deviation `δ(N)`
(Corollary 5.5) and the number of subdivision trees (Corollary 5.10) take time linear in the
number of arcs, and that the subdivision trees can be listed with linear delay (Corollary 5.11),
are claims about the pseudocode of the paper's Algorithms 1–5 and about enumeration delay. The
repository has no encoding of a network as input and no cost model for such algorithms, and a
statement about the mere existence of some linear-time procedure would need both to be fixed
first.
-/

@[expose] public section

namespace WantedExt.Biology.ZigZagTrailDecompositionWanted

open Domains.Biology.Phylogenetics.TreeBasedNetworks
open Domains.Biology.Phylogenetics.TreeBasedNetworks.RootedBinaryPhyloNetwork

variable {X V : Type*} [Finite V] (N : RootedBinaryPhyloNetwork X V)

/-- **Tree-based networks are those without a W-fence** (Hayamizu, Corollary 4.6). A rooted binary
phylogenetic network is tree-based, that is has a subdivision tree, if and only if no maximal
zig-zag trail of it is a W-fence. -/
public theorem_wanted isTreeBased_iff_not_exists_isWFence :
  N.IsTreeBased ↔ ¬ ∃ Z : Set N.Arc, N.IsWFence Z

/-- **The subdivision trees of a tree-based network** (Hayamizu, Theorem 4.8). If `𝒵` is the
decomposition of a tree-based network `N` into maximal zig-zag trails, a set `S` of arcs is the
arc set of a subdivision tree of `N` if and only if, for every trail `Z` of `𝒵`, the arcs of `S`
in `Z` form a member of the family `S(Z)` (`subdivisionFamily`) of the paper's equation (1). Since
the trails partition the arcs, this says that the collection of the arc sets of the subdivision
trees is the direct product of the families `S(Z)`, `Z ∈ 𝒵`. -/
public theorem_wanted isSubdivisionTree_iff_forall_inter_mem_subdivisionFamily
    {𝒵 : Set (Set N.Arc)} (h𝒵 : N.IsTrailDecomposition 𝒵) (hN : N.IsTreeBased)
    (S : Set N.Arc) :
  N.IsSubdivisionTree S ↔ ∀ Z ∈ 𝒵, S ∩ Z ∈ N.subdivisionFamily Z

/-- **The number of subdivision trees** (Hayamizu, Corollary 5.7). If `𝒵` is the decomposition of
a rooted binary phylogenetic network `N` into maximal zig-zag trails, the number `α(N)` of arc sets
of subdivision trees of `N` is the product of the numbers `α(Z)` over `Z ∈ 𝒵`, equal to `0` for a
W-fence, `1` for an N-fence, `2` for a crown and `|A(Z)| / 2` for an M-fence (`trailCount`). -/
public theorem_wanted subdivisionTreeCount_eq_finprod_trailCount
    {𝒵 : Set (Set N.Arc)} (h𝒵 : N.IsTrailDecomposition 𝒵) :
  N.subdivisionTreeCount = ∏ᶠ (Z : Set N.Arc) (_ : Z ∈ 𝒵), N.trailCount Z

/-- **The deviation from being tree-based** (Hayamizu, Corollary 5.4). The least number `δ(N)` of
leaves whose attachment to arcs of a rooted binary phylogenetic network `N` makes it tree-based is
the number of W-fences in the decomposition of `N` into maximal zig-zag trails. -/
public theorem_wanted deviation_eq_ncard_isWFence :
  N.deviation = {Z : Set N.Arc | N.IsWFence Z}.ncard

/-- A maximal zig-zag trail is not both an M-fence and a W-fence: the arcs of a fence that is not a
crown can be listed in only two ways, one the reverse of the other, and the first two arcs of one
listing are the last two of the other. -/
public theorem_wanted not_isMFence_and_isWFence (Z : Set N.Arc) :
  ¬ (N.IsMFence Z ∧ N.IsWFence Z)

end WantedExt.Biology.ZigZagTrailDecompositionWanted
