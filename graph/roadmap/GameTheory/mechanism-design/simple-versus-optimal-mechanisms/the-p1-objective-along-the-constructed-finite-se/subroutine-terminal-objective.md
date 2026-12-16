# Subroutine terminal objective

Given `ObjectiveStepMargin vs gs κ δ Ds`, `0 < Ds`, `S0 : {S : SubState // Good vv δ S}`,
`vs ≤ vv i` for all `i ∈ S0.1.s`, `S0.1.γ ≤ gs`, and `κ ≤ ∏ i ∈ S0.1.s, (1 - sellQuantile
(S0.1.rr i) (vv i))`: there exists `N : ℕ` such that `U = ((stepG hDs)^[N] S0).1` satisfies `U.s
= ∅`, `N ≤ potTotal vv S0.1 / Ds + S0.1.s.card`, `R U.γ = R S0.1.γ + potTotal vv S0.1`, and
`hybridP1Objective S0.1.s S0.1.rr S0.1.γ ≤ contValue U.γ`.
