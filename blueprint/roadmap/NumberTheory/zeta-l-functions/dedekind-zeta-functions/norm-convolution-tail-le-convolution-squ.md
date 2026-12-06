# The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`, coefficientwise

**The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`, coefficientwise.** Let `U` be
real, let `ψ_n, g_n` be complex numbers and `z_n, b_n, b₀_n` real numbers such that, for every
`n ≥ 1`, `0 ≤ b₀_n ≤ b_n`, `|ψ_n| ≤ z_n` and `|g_n| ≤ (b ⍟ b)_n = Σ_{kl = n} b_k b_l`. Let
`g*_n = 0` if `n` is `⌈U⌉₊`-smooth (every prime factor of `n` is `< U`) and `g*_n = g_n`
otherwise, and let `e_n = (b ⍟ b)_n - (b₀ ⍟ b₀)_n` for `n < U` and `e_n = (b ⍟ b)_n` for
`n ≥ U`. Then for every `n`,

$$\Bigl|\sum_{kl = n} \psi_k\, g^*_l\Bigr| \le \sum_{kl = n} z_k\, e_l.$$

In Oesterlé's application, `ψ_n` and `g_n` are the coefficients of `Ψ(s + 1/2)` and `G(s + 1/2)`.
Since `G = ∏_p G_p` is an Euler product (his condition (C2)), `G(U, s) = ∏_{p < U} G_p(s)` has the
coefficients of `G` on the `⌈U⌉₊`-smooth numbers and `0` elsewhere, so by his (3.1.2)–(3.1.3) the
`g*_n` are the coefficients of `G(U*, s + 1/2) = G(s + 1/2) - G(U, s + 1/2)`. Let `-d` be a
fundamental discriminant with `d > 4`, `K = ℚ(√-d)`, let `q` run over the reduced positive definite
forms of discriminant `-d`, and let `a(q)` be the first coefficient of `q`. By his condition (C1)
one may take for `z_n` the coefficients of `ζ(2s)²` and for `b_n` those of
`ζ_K(s)/ζ(2s) = Σ_q (a(q)^{-s} + Σ_{(m, m') ∈ ℤ × ℕ*, gcd(m, m') = 1} q(m, m')^{-s})` (his (1.3.2)),
with `b₀_n` those of `Σ_q a(q)^{-s}`. Then `Σ_{kl = n} z_k e_l` are the coefficients of his series
`φ`: the square of `Σ_q (a(q)^{-s} ζ(2s) + Σ_{(m, m') ∈ ℤ × ℕ*} q(m, m')^{-s}) = ζ_K(s)` (his
(1.3.1)) less the terms `a(q)^{-s} a(q')^{-s} ζ(2s)²` with `a(q) a(q') < U`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (pp. 316–317).
