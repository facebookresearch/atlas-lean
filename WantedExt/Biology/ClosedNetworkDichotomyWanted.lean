/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TightNetworkClassCounting
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dichotomies for closed subclasses of phylogenetic network classes

These targets distinguish the class on the exact leaf set `[n]` from the slice
allowing arbitrary subsets of `[n]`. The all-tree-child and normal dichotomies use
their largest closed subclasses, not the pattern-occurrence argument for trees.

Source: Fuchs and Steel, <https://doi.org/10.1007/s11538-025-01536-9>, §§1–4;
<https://arxiv.org/abs/2506.23223v3>.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Phylogenetics.ClosedNetworkClasses

/-- Restricting a binary network to a nonempty subset of its leaf labels gives
one binary network up to label-preserving isomorphism.

Derived here: existence and uniqueness state explicitly that pruning and
suppressing yields a well-defined restriction on the isomorphism quotient.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.2 and Fig. 3. -/
theorem_wanted restriction_existsUnique (N : Network) (Y : Finset ℕ)
    (hY : Y.Nonempty) (hsub : Y ⊆ N.leafSet) : ∃! M, IsRestriction N Y M

/-- Trees, galled trees, galled networks, simplicial and semi-simplicial networks,
and networks with a positive bound on height or reticulation count are closed.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §1.3. -/
theorem_wanted listed_classes_closed :
    IsClosedClass trees ∧ IsClosedClass galledTrees ∧ IsClosedClass galled ∧
      IsClosedClass simplicial ∧ IsClosedClass semiSimplicial ∧
      (∀ k > 0, IsClosedClass (boundedReticulations k)) ∧
      (∀ k > 0, IsClosedClass (boundedHeight k))

/-- Neither all tree-child networks nor all tree-based networks form a closed class.
Tree-child closure fails under restriction; the tree-based class lacks a vertex bound.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, §§1.2–1.3. -/
theorem_wanted treeChild_and_treeBased_not_closed :
    ¬ RestrictionClosed treeChild ∧ ¬ HasVertexBound treeBased

/-- The class of all binary phylogenetic trees is tight.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Proposition 2.1. -/
theorem_wanted trees_tight : IsTight trees

/-- The class of all tree-child networks is tight and its largest closed subclass
is the class of galled trees.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Theorem 4.1 and Lemma 4.2. -/
theorem_wanted treeChild_tight_and_closedCore :
    IsTight treeChild ∧ closedCore treeChild = galledTrees

/-- The class of all normal networks is tight and its largest closed subclass
is the class of binary phylogenetic trees.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Lemma 4.4 and Theorem 4.5. -/
theorem_wanted normal_tight_and_closedCore : IsTight normal ∧ closedCore normal = trees

/-- Tree-child networks with at most `k` reticulations satisfy the class conditions
(P1) and (P2), but are not tight, for each positive `k`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Proposition 4.6. -/
theorem_wanted boundedTreeChild_not_tight (k : ℕ) (hk : 0 < k) :
    RelabelClosed (boundedTreeChild k) ∧ HasVertexBound (boundedTreeChild k) ∧
      ¬ IsTight (boundedTreeChild k)

/-- For bound one, the simplicial tree-child networks form a proper closed subclass
of the tree-child networks with that bound.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, proof of Proposition 4.6. -/
theorem_wanted boundedTreeChild_one_simplicial_witness :
    IsClosedClass (simplicial ∩ boundedTreeChild 1) ∧
      (simplicial ∩ boundedTreeChild 1 : Set Network) ⊂ boundedTreeChild 1

/-- For each bound `k ≥ 2`, the class of tree-child networks with at most `k`
reticulations is not closed under restriction. Its largest closed subclass consists
of the galled trees with that bound, whose limiting fraction is `2^k k!/(2k)!`,
the reciprocal of `(2k−1)!!`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, proof of Proposition 4.6, (8). -/
theorem_wanted boundedTreeChild_galled_witness (k : ℕ) (hk : 2 ≤ k) :
    closedCore (boundedTreeChild k) = galledTrees ∩ boundedReticulations k ∧
      ¬ RestrictionClosed (boundedTreeChild k) ∧
      Tendsto (proportion (galledTrees ∩ boundedReticulations k) (boundedTreeChild k)) atTop
        (𝓝 ((2 : ℝ) ^ k * (k.factorial : ℝ) / ((2 * k).factorial : ℝ)))

/-- The fraction of galled networks that are simplicial tends to `exp(-3/8)`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Proposition 3.1. -/
theorem_wanted simplicial_proportion_galled :
    Tendsto (proportion simplicial galled) atTop (𝓝 (Real.exp (-3 / 8)))

/-- The fraction of semi-simplicial networks that are simplicial tends to `exp(-1/16)`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Proposition 3.2. -/
theorem_wanted simplicial_proportion_semiSimplicial :
    Tendsto (proportion simplicial semiSimplicial) atTop (𝓝 (Real.exp (-1 / 16)))

/-- For `k ≥ 1`, the simplicial fraction within tree-child networks with at most
`k` reticulations tends to `2⁻ᵏ`. This only supplies a closed witness for `k = 1`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Remark 4.7. -/
theorem_wanted simplicial_proportion_boundedTreeChild (k : ℕ) (hk : 0 < k) :
    Tendsto (proportion simplicial (boundedTreeChild k)) atTop (𝓝 ((2 : ℝ) ^ k)⁻¹)

/-- If `k ≥ 2`, the simplicial subclass of tree-child networks with at most `k`
reticulations is not closed.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Remark 4.7. -/
theorem_wanted boundedTreeChild_simplicial_not_closed (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsClosedClass (simplicial ∩ boundedTreeChild k)

/-- The number of semi-simplicial networks on the exact label set `[ℓ]` is
asymptotic to the nested-radical constant times `ℓ⁻¹ (8/e²)^ℓ ℓ^(2ℓ)`.

Source: Fuchs and Steel, <https://arxiv.org/abs/2506.23223v3>, Theorem 3.3 and §7. -/
theorem_wanted semiSimplicial_count_asymptotic :
    Asymptotics.IsEquivalent atTop (fun ℓ : ℕ => (exactCount semiSimplicial ℓ : ℝ))
      (fun ℓ : ℕ =>
        Real.sqrt (2 * Real.sqrt (Real.exp 1 * Real.sqrt (Real.sqrt (Real.exp 1)))) / 4 *
          (ℓ : ℝ)⁻¹ * (8 / Real.exp 1 ^ 2) ^ ℓ * (ℓ : ℝ) ^ (2 * ℓ))

end Domains.Biology.Phylogenetics.ClosedNetworkClasses
