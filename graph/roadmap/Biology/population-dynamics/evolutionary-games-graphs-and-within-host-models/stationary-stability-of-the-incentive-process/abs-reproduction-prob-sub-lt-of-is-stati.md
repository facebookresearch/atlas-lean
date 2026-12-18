# Two-type stationary maxima and interior minima nearly solve `ā = p(ā)`

Let `p` be
reproduction weights on two types such that, at the population distributions `(x, 1 - x)` with
`0 ≤ x ≤ 1`, `p_0(x, 1 - x) + p_1(x, 1 - x) = 1`, and `p_0(x, 1 - x)` is continuous in `x` and
lies in `(0, 1)`. For every `ε > 0` there is `N₀` such that for every
`N > N₀` and every stationary distribution `s` of the incentive process with `N` individuals
(`IsStationary`), the population distribution `ā` of a state `a = (j, N - j)` satisfies
`|p_i(ā) - ā_i| < ε` for both types `i` whenever
* `0 < j < N` and `s` has a local maximum or a local minimum at `a`, compared with the states
  `(j - 1, N - j + 1)` and `(j + 1, N - j - 1)`, or
* `j = 0` and `s(0, N) ≥ s(1, N - 1)`, or `j = N` and `s(N, 0) ≥ s(N - 1, 1)`.

Source's version: for a continuous incentive and mutation matrix and sufficiently large `N`, local
maxima and minima of the stationary distribution of the incentive process on two types are local
minima of `D̂_d(E(ā), ā)` for `0 ≤ d < 1`, and interior extrema are local minima of
`D̂_1(E(ā), ā)`.

## Sources

- derived here, after Lemma 1 and the proof of Theorem 1 of M. Harper and D. Fryer, "Stationary stability for evolutionary dynamics in finite populations", Entropy 18 (2016) 316, https://doi.org/10.3390/e18090316; numbering of arXiv:1311.0941v3 (the version read), Section 4.
