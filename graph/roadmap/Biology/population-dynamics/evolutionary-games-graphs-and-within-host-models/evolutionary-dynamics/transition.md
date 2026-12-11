# Transition matrix of the three-strategy Moran process

For any real fitness functions `φ`,
the matrix on the states `State N` whose entry at `(x, y)` is
`(if y = x then 1 - ∑_{k ≠ l} p^{kl}(x) else 0) + ∑_{k ≠ l, y = x + e_k - e_l} p^{kl}(x)`, with
`p^{kl} = replaceProb φ N` and `x + e_k - e_l` computed in `ℕ`: the step in which an offspring of
type `k` replaces an individual of type `l ≠ k` has the weight `p^{kl}(x)`, and the counts stay
as they are with the remaining weight.

## Sources

- E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552), (18)–(20).
