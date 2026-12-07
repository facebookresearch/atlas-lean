# Every state but `0` reaches the top state

Let `a` and `b` be step probabilities that are
nonnegative and sum to at most `1` at every state `i ≤ N`, with `a` positive at the interior
states, `0 < a m` for `0 < m < N`. Then from every state `i` with `0 < i` some power of the
chain's matrix has a positive entry at `N`: `0 < (Matrix.of (prob a b N) ^ n) i N` for some
`n`.

## Sources

- derived here, from `Matrix.exists_pow_apply_pos_iff_reflTransGen` and the up-steps `i → i + 1`, which have positive probability at the interior states; the argument is the one of `Domains.Biology.Ecology.BdDbMoran.exists_pow_pos_univ`, which walks to the absorbing state one step at a time.
