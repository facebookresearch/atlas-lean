# The rectangle integral of `ψ(s) / (s - c)²`

Let `x₀, x₁, y₀, y₁` be real numbers and `c`
a complex number with `x₀ < Re c < x₁` and `y₀ < Im c < y₁`, let `Ω` be an open set containing the
closed rectangle `R` with corners `x₀ + iy₀` and `x₁ + iy₁`, and let `ψ` be holomorphic on `Ω`.
Then the boundary integral of `s ↦ ψ(s) (s - c)^{-2}` over `R` is `2πi ψ'(c)`.

The proof writes `ψ(s) (s - c)^{-2} = ψ(c) (s - c)^{-2} + ψ'(c) (s - c)^{-1} + k(s)` on the
boundary, with `k` the second-order divided difference of `ψ` at `c`, holomorphic on `Ω`; the term
`(s - c)^{-2}` integrates to `0` on the boundary against the antiderivative `-(s - c)^{-1}` side by
side, the term `(s - c)^{-1}` to `2πi`, and `k` to `0` by the Cauchy–Goursat theorem.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the residue of the double pole at `s = 1` in the evaluation of `J(U)`).
