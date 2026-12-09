# First-step equations of the absorption probabilities of a finite chain

Let `P` be a
stochastic matrix on a finite state space `X` and `z` an absorbing state, `P(z, z) = 1`, and let
`h(x) = limUnder atTop fun n => Pⁿ(x, z)`. Then `h(x) = ∑_y P(x, y) h(y)` for every state `x`.

## Sources

- derived here, from `Pⁿ⁺¹(x, z) = ∑_y P(x, y) Pⁿ(y, z)`.
