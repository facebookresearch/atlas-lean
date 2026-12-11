/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.PlanarFlatSplitSystems

/-! # Geometric representation theorems for flat split systems -/

@[expose] public section

namespace Phylogenetics.PlanarSplits

/-- For every finite label type `X` and system `S` of proper unordered splits, a pseudoline
arrangement inducing `S` exists exactly when a planar partial cube displays every split in `S`.
The drawing must have parallel equal-length edges in each class, disjoint edge interiors,
strictly convex internal faces, and an outer edge of every used class. There is no lower bound
on the number of labels in this equivalence.
Sources: Balvočiūtė, Bryant and Spillner, *When can splits be drawn in the plane?*,
arXiv:1509.06104, §§2.4 and 3 (zonotopal drawing and converse pseudoline construction). -/
theorem_wanted isFlat_iff_hasPlanarRepresentation {X : Type*} [Finite X] (S : SplitSystem X) :
    S.IsFlat ↔ S.HasPlanarRepresentation

/-- For a system of proper splits on a finite label type `X` with at least three labels,
there exists a pseudoline arrangement inducing the system if and only if a single loop-free,
acyclic oriented matroid of rank exactly three on `X` displays all the splits by its topes.
Sources: Balvočiūtė, Bryant and Spillner, arXiv:1509.06104, §§2.3–3 (the two oriented-matroid
representation lemmas). The cardinality restriction is explicit here: that rank is impossible
on fewer than three labels. -/
theorem_wanted isFlat_iff_rankThreeEncoded {X : Type*} [Fintype X] (hX : 3 ≤ Fintype.card X)
    (S : SplitSystem X) : S.IsFlat ↔ S.RankThreeEncoded

end Phylogenetics.PlanarSplits
