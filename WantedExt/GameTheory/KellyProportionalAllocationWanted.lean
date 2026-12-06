/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.KellyAllocation

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.GameTheory.MechanismDesign

/-- **Kelly's proportional allocation mechanism.** For finitely many users, positive capacity
`C`, and utilities `U i` concave, strictly increasing, and differentiable on `[0, ∞)`, return
the existing Kelly model with exactly that capacity and those utilities. Differentiability
at zero is relative to the nonnegative domain.

For nonnegative bids `w`, its price is `∑ j, w j / C`, allocation is
`C * w i / (∑ j, w j)` (zero when all bids vanish), and payoff is `U i (d i) - w i`.
Its price-taking equilibrium predicate holds the positive market-clearing price fixed during
deviations; its price-anticipating equilibrium predicate uses the general pure Nash predicate
with cost equal to negative payoff and recomputes the allocation after a unilateral deviation.
Its social optimum predicate maximizes total utility over nonnegative allocations with sum
at most `C`, using `VCG.welfare`.

Sources: Ramesh Johari, "The Price of Anarchy and the Design of Scalable Resource Allocation
Mechanisms", in *Algorithmic Game Theory*, Cambridge University Press, 2007; Frank P. Kelly,
"Charging and Rate Control for Elastic Traffic", *European Transactions on Telecommunications*
8(1) (1997), 33–37. -/
public def_wanted kellyProportionalAllocation (ι : Type*) [Fintype ι] [DecidableEq ι]
    (C : ℝ) (hC : 0 < C) (U : ι → ℝ → ℝ)
    (hU : ∀ i, Kelly.IsAdmissibleUtility (U i)) :
    {G : Kelly.Model ι // G.capacity = C ∧ G.utility = U}

end MetaMathlibExt
