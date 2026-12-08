# A nonnegative superharmonic function dominates the absorption probabilities

Let `P` be a
stochastic matrix on a finite state space `X` and `B` a finite set of absorbing states,
`P(b, b) = 1` for `b ∈ B`, and let `h_b(x) = limUnder atTop fun n => Pⁿ(x, b)`. If `u : X → ℝ` is
nonnegative and `∑_y P(x, y) u(y) ≤ u(x)` for every `x ∉ B`, then
`∑_{b ∈ B} h_b(x) u(b) ≤ u(x)` for every state `x`.

## Sources

- derived here from the decrease of the iterates `Pⁿ u` and the convergence of `Pⁿ(x, b)` (`Matrix.tendsto_pow_apply_of_absorbing`), as for the minimality of hitting probabilities among nonnegative solutions of the first-step equations (J. R. Norris, *Markov Chains* (1997), §1.3).
