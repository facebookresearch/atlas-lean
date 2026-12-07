# Values and Euler product of `|μ| ⋆ χ_D`

Let `D` be a fundamental discriminant, let
`χ_D(n) = (D/n)` be the Kronecker symbol, and let `ν_D = |μ| ⋆ χ_D` be the Dirichlet convolution of
the absolute value of the Möbius function with `χ_D`. Then `ν_D` is multiplicative; for every prime
`p` and `k ≥ 1`,

$$\nu_D(p^k) = \chi_D(p)^{k-1}\bigl(1 + \chi_D(p)\bigr);$$

every `ν_D(n)` is a nonnegative integer; and for `Re s > 1` the Euler product

$$\prod_p \frac{1 + p^{-s}}{1 - \chi_D(p)\, p^{-s}}$$

converges, to the L-series $\sum_{n \ge 1} \nu_D(n)\, n^{-s}$.

Here `χ_D` is the Kronecker symbol `MetaMathlibExt.kroneckerSym D`, `ν_D` is
`MetaMathlibExt.AbsMoebiusKronecker.nu D`, and the product, over `Nat.Primes`, is stated with
`HasProd`. For `D ≠ 1` and `K = ℚ(√D)`, the factorization `ζ_K = ζ · L(s, χ_D)` makes the product
`ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2), stated there for imaginary `K`), so that `ν_D(n)` is the
coefficient Oesterlé writes `ν_n`; that identification is not part of this statement. For `D = 1`,
`χ_1 = 1` and the product is `ζ(s)²/ζ(2s)`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.2) and §1.4 b) (p. 312).
