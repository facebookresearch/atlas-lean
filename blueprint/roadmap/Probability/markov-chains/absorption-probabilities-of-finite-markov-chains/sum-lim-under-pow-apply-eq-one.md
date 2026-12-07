# Absorption is certain when every state reaches the absorbing set

Let `P` be a stochastic
matrix on a finite state space `X` and `B` a finite set of absorbing states, `P(b, b) = 1` for
`b ∈ B`, such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some
`b ∈ B`. Then `∑_{b ∈ B} limUnder atTop (fun n => Pⁿ(x, b)) = 1` for every state `x`.

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Section 9.2; derived here from the uniqueness of solutions of the first-step equations (`Matrix.eq_of_harmonic`), which the sum and the constant `1` both solve.
