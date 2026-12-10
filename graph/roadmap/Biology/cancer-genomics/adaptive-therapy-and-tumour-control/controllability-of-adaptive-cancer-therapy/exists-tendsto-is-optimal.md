# Penalty approximation of the drug-window-constrained optimal control

Let the problem `P`
satisfy (i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`) and the window
compatibility condition (6) (`Problem.WindowCompatible`). Let `(Y ε, G ε, U ε)` solve the penalized
Problem (P_ε) for every `ε > 0` (`Problem.IsPenaltyOptimal`). Then there are a sequence
`εₘ > 0` with `εₘ → 0` and a solution `(ŷ, ĝ, û)` of Problem (P) (`Problem.IsOptimal`) such that
`U εₘ → û` weakly in `L²(0, T)` (`∫_{(0, T)} U εₘ v → ∫_{(0, T)} û v` for every `v ∈ L²(0, T)`),
`Y εₘ → ŷ` strongly in `L²(Q) = L²(0, T; L²(Ω))`, and the concentrations `s_{εₘ} → ŝ` strongly in
`L²(0, T)`, where `s_ε = drugConcentration M₀ (U ε)` and `ŝ = drugConcentration M₀ û`.

Condition (6) is assumed: the argument compares `(Y ε, U ε)` with a solution of (P), which
Theorem 1 provides under (6). Without (6) the window can be empty: for `s₋ = 2`, `s₊ = 1` and
`t₀ = T / 2` no profile lies in it (`DrugWindowConcentration.not_inWindow_of_lt`), so (P) has no
admissible triple, while (P_ε) still has solutions.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 3 and its proof, with condition (6) of Theorem 1, https://doi.org/10.48550/arXiv.2407.08345.
