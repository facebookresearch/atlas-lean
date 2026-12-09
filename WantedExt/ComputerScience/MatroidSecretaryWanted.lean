/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.MatroidSecretary

/-!
# Matroid secretary problem

Deferred facts about the matroid secretary experiment of
`Cslib.Algorithms.Lean.Online.MatroidSecretary`: the offline optimum is attained, the expected
accepted weight is the average over arrival orders, and a feasible strategy's expected accepted
weight is at most the optimum.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted

open Cslib.Algorithms.Lean.Online.MatroidSecretary
open CompetitiveFramework (Strategy)

/-- **Matroid secretary problem: optimum and payoff.** For a matroid secretary instance `P` on a
finite type and a causal strategy `A`:
* the offline optimum `P.opt` is the largest total weight `∑_{e ∈ I} w(e)` of an independent set
  `I`, and is attained;
* the expected accepted weight is `∑_σ Pr[σ] · w(accepted A (arrivals σ))` over the uniform
  arrival law;
* if `A` is feasible for `P.matroid`, its expected accepted weight is at most `P.opt`.
Unlike the model in §2 of the source, this statement permits an empty ground type.
No competitive-ratio guarantee is asserted.

Source: Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems,
and Online Mechanisms*, Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms
(SODA), 2007, pp. 434–443, §2. -/
theorem_wanted opt_expectedWeight {E : Type*} [Fintype E] [DecidableEq E] (P : Instance E)
    (A : Strategy (E × ℝ≥0) Bool) :
    IsGreatest
      {z | ∃ I : Finset E, P.matroid.Indep (I : Set E) ∧ z = ∑ e ∈ I, P.weight e} P.opt ∧
    P.expectedWeight A =
      ∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal *
        ∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ) ∧
    (Feasible P.matroid A → P.expectedWeight A ≤ (P.opt : ℝ))

end Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted

end
