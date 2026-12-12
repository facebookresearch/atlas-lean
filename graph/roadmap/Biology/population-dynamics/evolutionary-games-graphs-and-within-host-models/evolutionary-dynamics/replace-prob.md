# Replacement weights of the three-strategy Moran process

For fitness functions `φ`
(`φ k x` is the fitness of type `k` at the counts `x`; any real functions), a population size `N`,
counts `x : Fin 3 → ℕ` and types `k`, `l`, the weight
`p^{kl}(x) = (x_k φ_k(x) / S(x)) (x_l / N)`, with `S(x) = ∑ₘ xₘ φₘ(x)`: the source's weight of
choosing an individual of type `k` to reproduce, in proportion to its fitness, and, independently
and uniformly, one of type `l` to die. Lean's convention `x / 0 = 0` gives `0` when `S(x) = 0` or
`N = 0`.

## Sources

- E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552), (17)–(19).
