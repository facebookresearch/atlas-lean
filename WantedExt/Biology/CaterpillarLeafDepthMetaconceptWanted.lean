/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept
public import MathlibExt.Combinatorics.Digraph.Caterpillar
public import Mathlib.Analysis.Convex.Function

/-! # The caterpillar uniquely maximizes convex leaf depth metaconcepts -/

@[expose] public section

namespace WantedExt.Biology.CaterpillarLeafDepthMetaconceptWanted

open scoped NNReal
open WantedExt.Biology.LeafDepthMetaconceptWanted
open Digraph

/-- For every `n ≥ 1`, the caterpillar uniquely maximizes the first-order leaf
depth metaconcept among finite rooted tree shapes with `n` leaves and no vertex
with exactly one child. Equality holds exactly for root-preserving digraph
isomorphisms with the caterpillar. Since the caterpillar is binary, the same
conclusion holds on binary tree shapes by specializing `hbranch` to vertices
with zero or two children. Finite vertex types represent the source's finite
trees, and uniqueness concerns unordered, unlabelled shapes. The function is
strictly increasing and convex on inputs at least one; its value at zero is
unrestricted, accommodating the singleton case. Convexity uses nonnegative
real scalars, equivalently the usual real convex combinations on this domain.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Proposition 3.30 and the first
two parts of its proof (pp. 39–41); Section 2.1 (p. 8),
https://doi.org/10.1007/s11538-025-01509-y. -/
public theorem_wanted caterpillar_uniquely_maximizes_leafDepthMetaconcept
    {V : Type*} [Fintype V] (n : ℕ) (hn : 1 ≤ n) (f : ℝ≥0 → ℝ)
    (hincreasing : StrictMonoOn f (Set.Ici 1))
    (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f)
    (G : Digraph V) [DecidableRel G.Adj] (r : V)
    (hrooted : G.IsRootedTree r)
    (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
    (hleaves : G.leaves.card = n) :
    (caterpillar n).IsRootedTree (caterpillarRoot n hn) ∧
    (∀ v, (Finset.univ.filter ((caterpillar n).Adj v)).card = 0 ∨
      (Finset.univ.filter ((caterpillar n).Adj v)).card = 2) ∧
    (caterpillar n).leaves.card = n ∧
    leafDepthMetaconcept G r f ≤
      leafDepthMetaconcept (caterpillar n) (caterpillarRoot n hn) f ∧
    (leafDepthMetaconcept G r f =
        leafDepthMetaconcept (caterpillar n) (caterpillarRoot n hn) f ↔
      ∃ e : V ≃ Fin (2 * n - 1), e r = caterpillarRoot n hn ∧
        ∀ u v, G.Adj u v ↔ (caterpillar n).Adj (e u) (e v))

end WantedExt.Biology.CaterpillarLeafDepthMetaconceptWanted
