# Kendall's law gives the birth–death spectrum constant

For a linear birth–death process
with birth rate `b` and death rate `d`, `0 ≤ d < b`, Kendall's law `p_j(s) = prob b d s j`, net
growth rate `λ = b - d`, extinction probability `p = d / b`, `q = 1 - p`, and every `j ≥ 1`,
`∫_0^∞ e^{-λ s} p_j(s) ds = (q / λ) ∫_0^1 (1 - y) y^{j-1} / (1 - p y) dy`, by the change of
variables `y = (e^{λ s} - 1) / (e^{λ s} - p)`.

## Sources

- E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565, arXiv:2307.03346, Section 6.8, Eqs. (65)–(66); D. G. Kendall, Ann. Math. Statist. 19 (1948).
