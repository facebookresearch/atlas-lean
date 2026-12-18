/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Maximum likelihood under no common mechanism equals maximum parsimony

A phylogenetic tree (Tuffley and Steel 1997) is a tree with no vertex of degree two
whose leaves (degree one) carry distinct labels from the taxon set `X`, every leaf labelled; for
a rooted tree the root, and only the root, may have degree two, and it may be a leaf. An `r`-state
character is a map `χ : X → S` with `|S| = r ≥ 2`; an extension `χ̂` is a state at every vertex
agreeing with `χ` at the leaves; its changing number `ch(χ̂)` counts the edges whose endpoints get
different states, and the length `l(χ, T)` is the least changing number of an extension.

In the fully symmetric model the root state is uniform, a net change across an edge `e`
has probability `p_e`, with each of the other `r - 1` states then equally likely, changes on
different edges are independent, and `0 ≤ p_e ≤ (r - 1) / r` (the endpoints are included for
compactness). So
`P[χ̂ | T, p] = (1 / r) ∏_{e unchanged} (1 - p_e) ∏_{e changed} p_e / (r - 1)` and
`P[χ | T, p] = ∑_{χ̂ extends χ} P[χ̂ | T, p]`. The value does not depend on the root (stationarity
and reversibility), so the same formula serves unrooted and rooted trees. Under *no common
mechanism* each character has its own parameter vector over the whole box, and characters are
independent, so the likelihood of `χ₁, …, χ_k` is `∏ᵢ P[χᵢ | T, pᵢ]`.

Recorded: the single-character maximum for unrooted trees
(`max_p P[χ | T, p] = r ^ (-(l(χ, T) + 1))` for one character); its rooted case is proved in
`Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted`,
which also defines the rooted trees and the single-character model used here; the joint maximum
(which is `r ^ (-(l(X, T) + k))`, `l(X, T)` the total length); the tree comparison (over any
finite family of candidate trees, the maximum-likelihood trees under no common mechanism are
exactly the maximum-parsimony trees); and
the root-state comparison (at every root vertex, leaves included, the maximum-likelihood and
maximum-parsimony estimates of the root state agree).

The trees have their own carriers (`UnrootedPhyloTree` here, `RootedPhyloTree` in the
rooted-case module): the shared phylogenetic-tree predicate with the degree condition is not yet
in the repository.
The parsimony module `CSLibExt.Bioinformatics.Phylogenetics.Parsimony` concerns rooted strictly
binary trees.

Sources: C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a
simple model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
doi:10.1007/BF02459467.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyRootStates
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyNcmMlIffMp

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

attribute [instance] UnrootedPhyloTree.fintype UnrootedPhyloTree.decRel

variable {X S : Type} [Fintype S]

/-- **Single-character maximum, unrooted** (Tuffley and Steel 1997): for an `r`-state character
`χ` (`r ≥ 2`) on an unrooted phylogenetic tree `T`, the maximum of `P[χ | T, p]` over the
parameter box is `r ^ (-(l(χ, T) + 1))`.

Source: Tuffley and Steel (1997). -/
public theorem_wanted isGreatest_charProb_unrooted (hS : 2 ≤ Fintype.card S)
    (T : UnrootedPhyloTree X) (χ : X → S) :
    IsGreatest {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p χ}
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label χ + 1))⁻¹)

/-- **The joint maximum under no common mechanism** (Tuffley and Steel 1997): for
`k` characters on an unrooted phylogenetic tree `T`, the largest joint likelihood with one
parameter vector per character is `r ^ (-(l(X, T) + k))`.

Source: Tuffley and Steel (1997). -/
public theorem_wanted isGreatest_ncmLikelihoods (hS : 2 ≤ Fintype.card S) {k : ℕ}
    (T : UnrootedPhyloTree X) (χ : Fin k → X → S) :
    IsGreatest (ncmLikelihoods T χ) (((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹)

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
