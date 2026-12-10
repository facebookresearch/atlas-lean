# Invariance of mirror-image responses under memory-n adaptive dynamics

Let `R, S, T, P`
be any stage payoffs, `s` a sequence of `n` moves (`true` for `C`, `false` for `D`), and
`a = (C s; D s)`, `b = (D s; C s)` the histories of `n + 1` outcomes whose oldest outcome is `CD`,
respectively `DC`, and whose later outcomes are `s₁s₁, …, sₙsₙ`. Let `p` solve
`ṗ = adaptiveDynamics R S T P p` at every time of a preconnected set `I ⊆ ℝ` (an interval), with
every coordinate of `p(t)` in `(0, 1)`. If `p_a(t₀) = p_b(t₀)` at some `t₀ ∈ I`, then
`p_a(t) = p_b(t)` for every `t ∈ I`.

## Sources

- P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Methods, Proposition 7 and Eqs. (40)–(44), for memory-`(n + 1)` strategies. The source shows that the first-order change of the payoff along `e_a - e_b` vanishes where `p_a = p_b`; the closed form of the stationary distribution along coordinate lines, the resulting factorization of `ṗ_a - ṗ_b` and the uniqueness argument are derived here.
