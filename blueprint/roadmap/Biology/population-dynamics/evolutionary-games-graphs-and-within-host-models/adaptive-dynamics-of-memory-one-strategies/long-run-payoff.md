# Long-run payoff of memory-n strategies

For stage payoffs `R, S, T, P` after the outcomes
`CC, CD, DC, DD` and vectors `p, q` indexed by histories, the long-run payoff of `p` against `q` is
`∑ₕ vₕ f(h)`, where `f(h)` is the stage payoff of the latest outcome of `h` and `v` is a stationary
distribution of `transition p q` (`v ≥ 0`, `∑ v = 1`, `v M = v`), chosen with `Classical.choose`
when the entries of `p` and `q` lie in `[0, 1]` (any one of them when there are several), and
`v = 0` otherwise.

## Sources

- P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (5) (memory one) and Methods, proof of Proposition 7 (`A = π(v)`); the choice among several stationary distributions and the value outside `[0, 1]` are conventions of this definition.
