# Maximum principle for subharmonic functions of a finite Markov chain

Let `P` be a
stochastic matrix on a finite state space `X`, and let `B` be a set of states such that every state
`x ∉ B` reaches `B`: there are `n ∈ ℕ` and `b ∈ B` with `Pⁿ(x, b) > 0`. If `d : X → ℝ` satisfies
`d(x) ≤ ∑_y P(x, y) d(y)` at every `x ∉ B`, and `d(b) ≤ 0` for every `b ∈ B`, then `d(x) ≤ 0` for
every state `x`.

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), proof of Proposition 9.1, for harmonic functions of an irreducible chain that vanish on `B`; the same argument gives the statement here, derived here.
