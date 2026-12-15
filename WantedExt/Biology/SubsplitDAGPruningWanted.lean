/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.SubsplitDAGPruning
public import Mathlib.Basic.Real.Basic

/-!
# Per-edge marginal likelihoods and postorder evaluation on a subsplit DAG

This module states the per-edge identity of the generalized pruning algorithm for a subsplit DAG.
It also defines the product across sites and its edgewise branch-length objective without promoting
either definition to a theorem. It reuses the rooted topologies, topology weights, transition
matrices, Felsenstein pruning vectors and marginal partial likelihood vectors from
`Cslib.Bioinformatics.Phylogenetics.SubsplitDAGPruning`.

A `TopologyContext` is a full rooted topology with one subtree removed. The rootward probability
and partial-likelihood vector of an edge context are defined from its sibling subtrees and its path
to the root. Thus the per-edge identity needs no abstract stand-in for the source's rootward
topologies and assumes none of the prior or likelihood factorizations that it is meant to conclude.

The separate postorder statement records the rootward pass as an actual dynamic program. A
postorder lists each child subsplit of an ordinary parent before that parent; `postorderPass` folds
the recursion already proved by `marginalPartialLik_eq_mul` over that list. Its hypotheses make the
support condition and leaf boundary explicit.

## References

* [S.-H. Jun et al., *A topology-marginal composite likelihood via a generalized phylogenetic
  pruning algorithm* (Eqs. (7)–(10), (22)–(28), Lemmas 1 and 3)][jun2023subsplit].
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.SubsplitDAGPruningWanted

open Finset
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.SubsplitDAGPruning
open Cslib.Bioinformatics.Phylogenetics.SubsplitDAGPruning.Topology

universe u v w z

-- A subsplit, using the ordered pair of its left and right clades.
abbrev Subsplit (X : Type u) := Finset X × Finset X

-- A subsplit is either a leaf subsplit or an ordinary subsplit with two nonempty disjoint
-- clades in canonical order. The universal-ancestor pair is not an ordinary subsplit.
def IsValidSubsplit {X : Type u} [LinearOrder X] (q : Subsplit X) : Prop :=
  (q.2 = ∅ ∧ q.1.card = 1) ∨
    (Disjoint q.1 q.2 ∧ q.2.Nonempty ∧ q.1.min < q.2.min)

-- A rooted topology with one subtree removed: `root` is the bare hole; `left c r` puts the
-- context `c` on the left of a node with right subtree `r`; `right l c` is its mirror image.
inductive TopologyContext (X : Type u) where
  -- The context consisting only of its hole.
  | root
  -- Extend a context through the left child of a node.
  | left : TopologyContext X → Topology X → TopologyContext X
  -- Extend a context through the right child of a node.
  | right : Topology X → TopologyContext X → TopologyContext X
  deriving DecidableEq

namespace TopologyContext

variable {X : Type u} [LinearOrder X]

-- Fill the hole of a topology context.
def plug : TopologyContext X → Topology X → Topology X
  | .root, τ => τ
  | .left c r, τ => .node (plug c τ) r
  | .right l c, τ => .node l (plug c τ)

-- The root subsplit after filling a context whose hole has root subsplit `q`.
def rootSplitFrom (q : Subsplit X) : TopologyContext X → Subsplit X
  | .root => q
  | .left c r =>
      let u := rootSplitFrom q c
      (u.1 ∪ u.2, r.taxa)
  | .right l c =>
      let u := rootSplitFrom q c
      (l.taxa, u.1 ∪ u.2)

-- One layer on the path from the hole to the root.
structure Layer (X : Type u) where
  -- The parent subsplit at this layer.
  parent : Subsplit X
  -- The subsplit on the path toward the hole.
  child : Subsplit X
  -- The sibling topology off that path.
  sibling : Topology X
  deriving DecidableEq

-- The layers from the hole outward to the root.
def layers (q : Subsplit X) : (c : TopologyContext X) → List (Layer X)
  | .root => []
  | .left c r =>
      let child := rootSplitFrom q c
      layers q c ++ [⟨(child.1 ∪ child.2, r.taxa), child, r⟩]
  | .right l c =>
      let child := rootSplitFrom q c
      layers q c ++ [⟨(l.taxa, child.1 ∪ child.2), child, l⟩]

-- Propagate the likelihood of everything rootward of a layer from its parent state to the state
-- at the child on the path to the hole, including the sibling subtree.
noncomputable def propagateOutside {S : Type v} [Fintype S]
    (M : Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ)
    (outside : S → ℝ) (layer : Layer X) : S → ℝ := fun b =>
  ∑ a, outside a * M layer.parent layer.child a b *
    ∑ d, M layer.parent layer.sibling.rootSplit a d * prune obs (toTree M layer.sibling) d

-- The rootward partial likelihood vector at the parent of the hole edge. The first layer supplies
-- the sibling of the target edge; the remaining layers carry the likelihood from the root to that
-- parent. A bare context has no edge and gives zero.
noncomputable def rootwardPartialLikelihood {S : Type v} [Fintype S]
    (π : S → ℝ) (M : Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ)
    (q : Subsplit X) (c : TopologyContext X) : S → ℝ :=
  match layers q c with
  | [] => 0
  | direct :: outer =>
      let outside := outer.reverse.foldl (fun r layer => propagateOutside M obs r layer) π
      fun a => outside a *
        ∑ b, M direct.parent direct.sibling.rootSplit a b *
          prune obs (toTree M direct.sibling) b

-- The prior probability of a rootward topology context, excluding the conditional probability of
-- the target edge and the prior of the topology below its child. A bare context has no edge and
-- gives zero.
noncomputable def rootwardProbability
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (q : Subsplit X) (c : TopologyContext X) : ℝ :=
  match layers q c with
  | [] => 0
  | direct :: outer =>
      rootProbability (rootSplitFrom q c) *
        (P direct.sibling.rootSplit direct.parent * topologyProb P direct.sibling) *
        (outer.map fun layer =>
          P layer.child layer.parent *
            (P layer.sibling.rootSplit layer.parent * topologyProb P layer.sibling)).prod

end TopologyContext

-- The topology uses only subsplits from `D`.
def usesOnly {X : Type u} [LinearOrder X] (D : Finset (Subsplit X)) : Topology X → Bool
  | .leaf x => decide (({x}, ∅) ∈ D)
  | .node l r =>
      decide (((l.taxa, r.taxa) : Subsplit X) ∈ D) && usesOnly D l && usesOnly D r

-- The full rooted topologies on `L` encoded by the subsplit nodes `D`.
def dagTopologies {X : Type u} [LinearOrder X] (L : Finset X) (D : Finset (Subsplit X)) :
    Finset (Topology X) :=
  (topologies L).filter fun τ => usesOnly D τ = true

-- Root-subsplits and child subsplits carry probability distributions supported on the DAG.
-- For an ordinary parent, there is one normalized child distribution for each of its two clades.
def IsSubsplitDAGPrior {X : Type u} [LinearOrder X]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ) : Prop :=
  (∀ q, 0 ≤ rootProbability q) ∧
  (∀ q, q ∉ D ∨ q.1 ∪ q.2 ≠ L → rootProbability q = 0) ∧
  (∑ q ∈ D with q.1 ∪ q.2 = L, rootProbability q) = 1 ∧
  (∀ child parent, 0 ≤ P child parent) ∧
  ∀ parent ∈ D, parent.2 ≠ ∅ → ∀ C, C = parent.1 ∨ C = parent.2 →
    (∀ child, child ∉ D ∨ child.1 ∪ child.2 ≠ C → P child parent = 0) ∧
    (∑ child ∈ D with child.1 ∪ child.2 = C, P child parent) = 1

-- The contexts of occurrences of the edge `t → s` in a topology.
def edgeContexts {X : Type u} [LinearOrder X] (t s : Subsplit X) :
    Topology X → Finset (TopologyContext X)
  | .leaf _ => ∅
  | .node l r =>
      let parent : Subsplit X := (l.taxa, r.taxa)
      let directLeft :=
        if parent = t ∧ l.rootSplit = s then {TopologyContext.left .root r} else ∅
      let directRight :=
        if parent = t ∧ r.rootSplit = s then {TopologyContext.right l .root} else ∅
      directLeft ∪ directRight ∪
        (edgeContexts t s l).image (fun c => .left c r) ∪
        (edgeContexts t s r).image (fun c => .right l c)

-- The distinct rootward topology contexts of `t → s` in the topologies encoded by `D`.
def rootwardContexts {X : Type u} [LinearOrder X] (L : Finset X) (D : Finset (Subsplit X))
    (t s : Subsplit X) : Finset (TopologyContext X) :=
  (dagTopologies L D).biUnion (edgeContexts t s)

-- The full-topology prior: the probability of its root subsplit times the conditional edge
-- probabilities below it.
noncomputable def fullTopologyProbability {X : Type u} [LinearOrder X]
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (τ : Topology X) : ℝ :=
  rootProbability τ.rootSplit * topologyProb P τ

-- The likelihood of one site's observations on a full topology, with root distribution `π`.
noncomputable def siteLikelihood {X : Type u} {S : Type v} [LinearOrder X] [Fintype S]
    (π : S → ℝ) (M : Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ)
    (τ : Topology X) : ℝ :=
  ∑ a, π a * prune obs (toTree M τ) a

-- A full rooted topology contains the edge `t → s` when `edgeContexts t s` is nonempty.
def containsEdge {X : Type u} [LinearOrder X] (t s : Subsplit X) (τ : Topology X) : Bool :=
  decide ((edgeContexts t s τ).card ≠ 0)

-- The prior probability of the edge `t → s`.
noncomputable def edgeProbability {X : Type u} [LinearOrder X]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (t s : Subsplit X) : ℝ :=
  ∑ τ ∈ dagTopologies L D, if containsEdge t s τ then fullTopologyProbability rootProbability P τ
    else 0

-- The per-edge marginal likelihood of one site: the full-topology likelihood averaged under the
-- prior conditioned on the event that the topology contains `t → s`. A quotient by zero is `0`.
noncomputable def perEdgeMarginalLikelihood {X : Type u} {S : Type v}
    [LinearOrder X] [Fintype S] (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (M : Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ) (π : S → ℝ)
    (t s : Subsplit X) : ℝ :=
  ∑ τ ∈ dagTopologies L D, if containsEdge t s τ then
    siteLikelihood π M obs τ * fullTopologyProbability rootProbability P τ /
      edgeProbability L D rootProbability P t s else 0

-- The rootward-topology-marginalized partial likelihood vector `r(t)` for the edge `t → s`.
noncomputable def rootwardMarginalPartialLikelihood
    {X : Type u} {S : Type v} [LinearOrder X] [Fintype S]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (M : Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ) (π : S → ℝ)
    (t s : Subsplit X) (a : S) : ℝ :=
  ∑ c ∈ rootwardContexts L D t s,
    c.rootwardPartialLikelihood π M obs s a * c.rootwardProbability rootProbability P s

-- The unconditional probability `P(t)` of the parent clade of the edge `t → s`, as the sum of
-- its rootward topology probabilities.
noncomputable def parentCladeProbability {X : Type u} [LinearOrder X]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (t s : Subsplit X) : ℝ :=
  ∑ c ∈ rootwardContexts L D t s, c.rootwardProbability rootProbability P s

-- The factorized value from Lemma 3, `r(t)ᵀ M(t → s) p(s) / P(t)`.
noncomputable def factorizedEdgeLikelihood
    {X : Type u} {S : Type v} [LinearOrder X] [Fintype S]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (M : Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ) (π : S → ℝ)
    (t s : Subsplit X) : ℝ :=
  (∑ a, rootwardMarginalPartialLikelihood L D rootProbability P M obs π t s a *
      ∑ b, M t s a b * marginalPartialLik P M obs s b) /
    parentCladeProbability L D rootProbability P t s

-- The product, across independent sites, of the per-edge marginal likelihoods at branch length
-- `θ`.
noncomputable def perEdgeCompositeLikelihood
    {X : Type u} {S : Type v} {Site : Type z} [LinearOrder X] [Fintype S] [Fintype Site]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (M : ℝ → Subsplit X → Subsplit X → S → S → ℝ) (obs : Site → X → S → ℝ)
    (π : Site → S → ℝ) (t s : Subsplit X) (θ : ℝ) : ℝ :=
  ∏ i, perEdgeMarginalLikelihood L D rootProbability P (M θ) (obs i) (π i) t s

-- A branch length is edgewise optimal when it maximizes the per-edge composite likelihood. This is
-- only the one-edge objective; it asserts neither that a maximizer exists nor that sequential edge
-- updates maximize the full likelihood.
noncomputable def IsEdgewiseOptimalBranchLength
    {X : Type u} {S : Type v} {Site : Type z} [LinearOrder X] [Fintype S] [Fintype Site]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (M : ℝ → Subsplit X → Subsplit X → S → S → ℝ) (obs : Site → X → S → ℝ)
    (π : Site → S → ℝ) (t s : Subsplit X) (θstar : ℝ) : Prop :=
  ∀ θ, perEdgeCompositeLikelihood L D rootProbability P M obs π t s θ ≤
    perEdgeCompositeLikelihood L D rootProbability P M obs π t s θstar

/-- **Per-edge marginal likelihood.**
Let `D` consist of valid leaf subsplits and ordinary subsplits with two nonempty disjoint clades on
`L`. Its prior has nonnegative root and child weights supported on `D`: the root weights sum to one,
and for each clade of each ordinary parent its child weights sum to one. Let `t → s` resolve either
clade of `t`, with nonzero conditional edge weight and nonzero parent-clade probability.

For every parameter `θ` and family `M θ` of transition matrices,

`ℓ(t → s; θ) = r(t)ᵀ M(θ(t → s)) p(s) / P(t)`.

Here `ℓ(t → s; θ)` is the site likelihood averaged under the prior conditioned on full rooted
`D`-topologies that contain `t → s`; `r(t)` sums each rootward context's partial-likelihood
vector times its prior weight; `p(s)` is the marginal partial-likelihood vector below `s`; and
`P(t)` is the total weight of the rootward contexts. These quantities are defined from full
topologies, so no prior or likelihood factorization is assumed. For the source's branch-length
reading, only the transition matrix on `t → s` needs to vary with `θ`.

Source: [S.-H. Jun et al., *A topology-marginal composite likelihood via a generalized phylogenetic
pruning algorithm* (Eqs. (22)–(26), Lemma 3)][jun2023subsplit]. -/
public theorem_wanted perEdgeMarginalLikelihood_eq_factorized
    {X : Type u} {S : Type v} [LinearOrder X] [Fintype S]
    (L : Finset X) (D : Finset (Subsplit X))
    (rootProbability : Subsplit X → ℝ) (P : Subsplit X → Subsplit X → ℝ)
    (M : ℝ → Subsplit X → Subsplit X → S → S → ℝ) (obs : X → S → ℝ)
    (π : S → ℝ) (t s : Subsplit X)
    (hvalid : ∀ q ∈ D, IsValidSubsplit q)
    (hprior : IsSubsplitDAGPrior L D rootProbability P)
    (ht : t ∈ D) (hs : s ∈ D) (hclade : s.1 ∪ s.2 = t.1 ∨ s.1 ∪ s.2 = t.2)
    (hparent : parentCladeProbability L D rootProbability P t s ≠ 0)
    (hchild : P s t ≠ 0) :
    ∀ θ : ℝ,
      perEdgeMarginalLikelihood L D rootProbability P (M θ) obs π t s =
        factorizedEdgeLikelihood L D rootProbability P (M θ) obs π t s

-- A child subsplit resolves one of the two clades of an ordinary parent. Leaf subsplits have no
-- children.
def IsChild {X : Type u} [LinearOrder X] (t s : Subsplit X) : Prop :=
  t.2.Nonempty ∧ (s.1 ∪ s.2 = t.1 ∨ s.1 ∪ s.2 = t.2)

-- A list contains each node of `D` once and puts every child subsplit before its parent.
def IsPostorder {X : Type u} [LinearOrder X] (D : Finset (Subsplit X))
    (order : List (Subsplit X)) : Prop :=
  order.Nodup ∧ order.toFinset = D ∧
    ∀ t ∈ D, ∀ s ∈ D, IsChild t s → order.idxOf s < order.idxOf t

-- One dynamic-programming update of a subsplit's marginal partial likelihood vector, using the
-- values already stored for its child subsplits. A leaf subsplit uses its observed tip vector.
noncomputable def postorderValue
    {X : Type u} {S : Type v} {R : Type w} [LinearOrder X] [Fintype S] [CommSemiring R]
    (D : Finset (Subsplit X)) (P : Subsplit X → Subsplit X → R)
    (M : Subsplit X → Subsplit X → S → S → R) (obs : X → S → R)
    (tip : Subsplit X → X) (table : Subsplit X → S → R) (t : Subsplit X) : S → R :=
  if t.2 = ∅ then obs (tip t)
  else fun a =>
    (∑ s ∈ D with s.1 ∪ s.2 = t.1,
      (∑ b, M t s a b * table s b) * P s t) *
    ∑ s ∈ D with s.1 ∪ s.2 = t.2,
      (∑ b, M t s a b * table s b) * P s t

-- Fold the generalized-pruning update once over a proposed postorder.
noncomputable def postorderPass
    {X : Type u} {S : Type v} {R : Type w} [LinearOrder X] [Fintype S] [CommSemiring R]
    (D : Finset (Subsplit X)) (P : Subsplit X → Subsplit X → R)
    (M : Subsplit X → Subsplit X → S → S → R) (obs : X → S → R)
    (tip : Subsplit X → X) (order : List (Subsplit X)) : Subsplit X → S → R :=
  order.foldl (fun table t => Function.update table t (postorderValue D P M obs tip table t))
    (0 : Subsplit X → S → R)

/-- **All marginal partial likelihood vectors in one postorder pass.**
Let `D` be a finite set of leaf subsplits and ordinary subsplits with two nonempty disjoint clades;
the universal-ancestor pair `(X, ∅)` is not treated as an ordinary subsplit. Suppose the
conditional weight `P(s | t)` vanishes when `s` is not a node of `D`. Then a postorder listing
all children before their ordinary parents exists, and one fold over any such postorder computes
`marginalPartialLik P M obs t` at every node `t` of `D`.

This records the source's postorder dynamic-program consequence separately from Lemma 3. It makes
the support and leaf-boundary conditions explicit and does not assert a running-time bound.

Source: [S.-H. Jun et al., *A topology-marginal composite likelihood via a generalized phylogenetic
pruning algorithm* (Rootward traversal, Eq. (10), Lemma 1)][jun2023subsplit]. -/
public theorem_wanted exists_postorder_marginalPartialLik
    {X : Type u} {S : Type v} {R : Type w} [LinearOrder X] [Fintype S] [CommSemiring R]
    (D : Finset (Subsplit X)) (P : Subsplit X → Subsplit X → R)
    (M : Subsplit X → Subsplit X → S → S → R) (obs : X → S → R)
    (tip : Subsplit X → X)
    (hvalid : ∀ t ∈ D, IsValidSubsplit t)
    (htip : ∀ t ∈ D, t.2 = ∅ → t = ({tip t}, ∅))
    (hsupport : ∀ t ∈ D, ∀ s ∉ D, P s t = 0) :
    (∃ order : List (Subsplit X), IsPostorder D order) ∧
      ∀ order, IsPostorder D order → ∀ t ∈ D, ∀ a,
        postorderPass D P M obs tip order t a = marginalPartialLik P M obs t a

end WantedExt.Biology.SubsplitDAGPruningWanted
