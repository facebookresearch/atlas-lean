# Subroutine terminal objective T

Given `ObjectiveStepMargin vs gs κ δ Ds`, `0 < Ds`, `S0 : {S : SubStateT // GoodT vv δ S}`,
`vs ≤ vv i` for all `i ∈ S0.1.s`, `S0.1.γ ≤ gs`, and `κ ≤ ∏ i ∈ S0.1.s, (1 - sellQuantile
(S0.1.rr i) (vv i))`: there exists `N : ℕ` such that `U = ((stepGT hDs)^[N] S0).1` satisfies
`U.s = ∅`, `N ≤ potTotalT vv S0.1 / Ds + S0.1.s.card`, `R U.γ = R S0.1.γ + potTotalT vv S0.1`,
and `hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ contValue U.γ`.
