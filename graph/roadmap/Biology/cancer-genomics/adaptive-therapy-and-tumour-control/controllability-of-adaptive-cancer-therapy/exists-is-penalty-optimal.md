# Existence of a penalized optimal control

Let the problem `P` satisfy (i)–(ii) with
`λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`). Then for every `ε > 0` the penalized
Problem (P_ε) has a solution: a supply `u ∈ L²(0, T)` with state `(y, g)` minimizing
`J_ε(y, u) = J(y, u) + ε⁻¹ (∫_{(0, T)} (s - s₊)₊² + ∫_{(t₀, T)} (s₋ - s)₊²)` among all supplies in
`L²(0, T)` with a state (`Problem.IsPenaltyOptimal`).

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 2, https://doi.org/10.48550/arXiv.2407.08345.
