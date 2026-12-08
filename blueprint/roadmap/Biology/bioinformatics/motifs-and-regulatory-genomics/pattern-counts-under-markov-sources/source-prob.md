# Law of a text from an order-`m` Markov source

For a finite alphabet `A`, `m : ℕ`, a
starting function `μ` on the words of length `m` and transition weights `π(c, b)` from a context `c`
of `m` letters to a letter `b`, `sourceProb μ π x` is
`μ(x₁ ⋯ x_m) ∏_{i=m+1}^{ℓ} π(x_{i-m} ⋯ x_{i-1}, xᵢ)` for a text `x = x₁ ⋯ x_ℓ` with `ℓ ≥ m`, and `0`
for a text shorter than `m`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 2.3 (`μ(a) = P(X₁ᵐ = a)` and `π(a, b) = P(Xᵢ = b | X_{i-m}^{i-1} = a)`).
