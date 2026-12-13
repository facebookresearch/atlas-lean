# Half of the zeros of a typical sign polynomial lie in the disc

For large `n`, all but `o(2^n)` of the `2^n` [sign polynomials](sign-poly.md)
`P(z) = ∑_{k=1}^{n} ε_k z^k` (`ε_k = ±1`) have `n/2 + o(n)` zeros, counted with multiplicity, in
the open unit disc `D = {z : |z| < 1}` ([the zero count in the open unit disc](disc-root-count.md)):
for all `ε, δ > 0`, eventually fewer than `ε·2^n` sign patterns have `|count - n/2| ≥ δ·n`.
"For large `n`" is `∃ N, ∀ n ≥ N`, and `N` may depend on both `ε` and `δ` (the `o(2^n)` and
`o(n)` bounds).

Its resolution: [Yakir's theorem on zeros of sign polynomials in the disc](conjecture-holds.md).
