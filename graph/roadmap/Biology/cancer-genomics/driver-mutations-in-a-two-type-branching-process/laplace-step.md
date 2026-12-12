# Laplace step `h_n`

With `λ = λ_{n+1}`, `δ = δ_n` and `r = r_n`:
`h_n(θ) = ν_n θ / (δ - λ)` if `λ < δ`, `h_n(θ) = ν_n θ / r` if `λ = δ`, and
`h_n(θ) = ν_n θ (r - 1)! / λ^r · Φ(-θ α_{n+1} / λ, r, 1 - δ / λ)` if `δ < λ`.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Corollary 2.
