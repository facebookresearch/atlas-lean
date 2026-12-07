# Long-run payoff of a memory-one strategy

For stage payoffs `R, S, T, P` and vectors
`p, q`, the long-run payoff of `p` against `q` is `u_q(p) = v · (R, S, T, P)`. For
`p, q ∈ [0, 1]⁴`, `v` is the stationary distribution of the outcome chain `M(p, q)`
(`markovMatrix`), a vector with `v ≥ 0`, `∑ v = 1` and `v M(p, q) = v`, that `Classical.choose`
picks from `exists_stationary` (any one of them when there are several); otherwise `v = 0`.

## Sources

- N. E. Glynatsi and V. A. Knight, Scientific Reports 10 (2020), 17287, Eqs. (2)–(3), which take `v` to be the stationary distribution; the choice among several, and the value outside `[0, 1]⁴`, are conventions of this definition.
