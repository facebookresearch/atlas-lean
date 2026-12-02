/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Seymour's second neighbourhood conjecture
-/
module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.SeymourSecondNeighborhoodWanted

/-! UnsolvedMath record `OPG-646`. -/

open Digraph.SecondNeighborhood

/-- Every finite nonempty oriented graph has a vertex whose outdegree is at
most its second outdegree. -/
def conjecture : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : Digraph V),
    IsOriented G → ∃ v : V, outDegree G v ≤ secondOutDegree G v

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Repo: every finite nonempty
oriented Digraph has v with |N+(v)| <= |N++(v)|, N++ = vertices at directed distance exactly
two. Standard statement; matches. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: R. Bourneuf, P. Charbit, S. Coulomb, S.
Thomasse, "A short proof of Seymour's Second Neighborhood Conjecture", arXiv:2611.32872 (calls
it "recently proved by OpenAI" and gives an alternative argument for the key step),
https://arxiv.org/abs/2611.32872. Moved from
`OpenConjectures/Combinatorics/SeymourSecondNeighborhood`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.SeymourSecondNeighborhoodWanted
