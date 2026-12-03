/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `AIM-COMBINATORICS-0172`, Sullivan Conjecture6.7.
Sullivan arXiv:math/0605646v1, printed p.7; finite/simple and exact-distance
neighborhood conventions p.1. See entry-relative SourceAudit.
-/
module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.SullivanMinimumNeighborhoodWanted

/-- Every finite nonempty simple digraph without loops or digons has a vertex
whose first and exact second out-neighborhoods together have size at least
twice the smaller of its first in- and out-neighborhoods. -/
noncomputable def conjecture : Prop :=
  ∀ (V : Type*) [Finite V] [Nonempty V] (G : Digraph V),
    Digraph.SecondNeighborhood.IsOriented G →
      ∃ v : V, 2 * min ({w : V | G.Adj w v}).ncard
        (Digraph.SecondNeighborhood.outNeighborhood G v).ncard ≤
        (Digraph.SecondNeighborhood.secondOutNeighborhood G v).ncard +
          (Digraph.SecondNeighborhood.outNeighborhood G v).ncard

-- Carried source audit `AIM-COMBINATORICS-0172` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Lean target: every finite nonempty oriented digraph (V : Type u) has v with
2*min(|N-(v)|,|N+(v)|) <= |N++(v)|+|N+(v)|. It follows from Seymour's second neighbourhood
conjecture: at a vertex with |N+(v)| <= |N++(v)|, 2*min(in,out) <= 2*out <= second+out.
Seymour's conjecture is claimed to be proved (unrefereed OpenAI manuscript, 2026-09-23;
independent short proof claimed by Bourneuf-Charbit-Coulomb-Thomasse, arXiv:2611.32872, preprint). The implication
Seymour's second-neighbourhood statement -> SullivanMinimumNeighborhood.conjecture.{u} is
kernel-checked in Lean 4.35.0 against the patched modules, including the universe transfer
(Seymour is stated for V : Type, Sullivan for V : Type u; finite V is transported to Fin n). The
entry's own status summary already notes the inequality is claimed to hold at any Seymour vertex. Polarity
is claimed to hold. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: OpenAI, "A proof of Seymour's second-neighborhood conjecture",
model-generated manuscript (September 23, 2026), openai/math commit adc7f1241b,
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf;
R. Bourneuf, P. Charbit, S. Coulomb, S. Thomasse, A short proof of Seymour's Second Neighborhood
Conjecture, arXiv:2611.32872, https://arxiv.org/abs/2611.32872. Moved from
`OpenConjectures/Combinatorics/SullivanMinimumNeighborhood`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.SullivanMinimumNeighborhoodWanted
