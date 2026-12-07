# Fixation probability of a birth–death chain

For `i ≤ N`, the limit `limUnder atTop` of
the entry `Pⁿ(i, N)` of the `n`-th power of the matrix `P = Matrix.of (BirthDeathChain.prob a b N)`
on the states `Fin (N + 1)` (`limUnder` takes an unspecified value where the limit does not
exist); for `i > N`, the value at `N`. The definition accepts any real weights `a` and `b`.

## Sources

- E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552), Section 2.1 (the fixation probability `π_i` of a birth–death process); D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Section 9.2 (absorption probabilities).
