/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BackwardInduction

@[expose] public section

/-!
# One-shot deviation principle for finite perfect-information games (wanted)

A pure profile of a finite perfect-information game without chance nodes is
subgame perfect exactly when it is a backward-induction profile. See the
declaration docstring for the precise statement and references.
-/

namespace MathlibExt.GameTheory

namespace PerfectInfoGame

namespace Profile

/-- **One-shot deviation principle for finite perfect-information games.** A pure profile of a
finite perfect-information game tree without chance nodes is a subgame-perfect equilibrium if
and only if at every decision node the prescribed action maximizes the mover's payoff among all
actions there, assuming the profile is followed in every subtree below. Finiteness is encoded in
the tree type `PerfectInfoGame` (finite depth, `Fin (n + 1)` actions per node); no hypotheses on
the player type are needed.

Sources: M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Lemma 98.2;
M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004, §5.5,
Proposition 172.1; B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and
Extensive Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007. -/
theorem_wanted isSubgamePerfect_iff_isBackwardInduction {ι : Type*} {t : PerfectInfoGame ι}
    (τ : Profile t) : τ.IsSubgamePerfect ↔ τ.IsBackwardInduction

end Profile

end PerfectInfoGame

end MathlibExt.GameTheory
