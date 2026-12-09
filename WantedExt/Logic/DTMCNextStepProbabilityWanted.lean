/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Next-step probability on a discrete-time Markov chain

On a countable-state chain, from a start state with finitely many successors, the path
measure of the event that the next state lies in a set `A` of states is the sum over the
successors of the transition probability weighted by the `0`–`1` indicator of `A`.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Algebra.Group.Indicator

@[expose] public section

namespace MathlibExt.Logic.DTMCNextStepProbabilityWanted

/-- **Next-step probability on a discrete-time Markov chain.** For a countable-state chain
`D` (`Cslib.Probabilistic.DTMC`), from any start state `s` whose successor set
`R(s) = {t : P(s, t) > 0}` is finite, the path measure (`DTMC.pathMeasure`) of the
next-state event `{π : π(1) ∈ A}` is the `P(s, ·)`-weighted sum of the `0`–`1` indicator
`χ_A` over `R(s)`. The page assumes finite successors at each state; the statement takes
the successor finset at the start state `s` with its defining property.

Sources: I. Tkachev and A. Abate, "Characterization and computation of infinite-horizon
specifications over Markov processes", Theoretical Computer Science 515 (2014), pp. 1–18,
doi:10.1016/j.tcs.2013.09.032 (§2.1, p. 3, equation (2.1), and §2.2, p. 4 of the authors'
copy, https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf); V. Forejt,
M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for
probabilistic systems", SFM 2011, LNCS 6659, Springer, 2011 (§2.2, pp. 3–4, Definition 3
and cylinder formula; §6.1, Definition 13, p. 26),
https://www.prismmodelchecker.org/papers/sfm11.pdf. -/
public theorem_wanted dtmc_nextStep_probability {S AP : Type*} [Countable S]
    (D : Cslib.Probabilistic.DTMC S AP) (s : S) (R : Finset S)
    (hR : ∀ t, t ∈ R ↔ 0 < D.transition s t) (A : Set S) :
    D.pathMeasure s {x : D.InfinitePath s | x.states 1 ∈ A} =
      ∑ t ∈ R, D.transition s t * A.indicator 1 t

end MathlibExt.Logic.DTMCNextStepProbabilityWanted
