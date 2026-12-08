# Jacobian matrix of the sensitive–resistant Hahnfeldt model

At the doses `u, v` and the
state `x = (N₁, N₂, K)`, with `N = N₁ + N₂` and `ℓ = log (N / K)`, the rows are
`(-λ₁ ℓ - λ₁ N₁ / N - τ₁ - β₁ u, -λ₁ N₁ / N + τ₂, λ₁ N₁ / K)`,
`(-λ₂ N₂ / N + τ₁, -λ₂ ℓ - λ₂ N₂ / N - τ₂, λ₂ N₂ / K)` and
`(b - (2 / 3) d K N ^ (-1 / 3), b - (2 / 3) d K N ^ (-1 / 3), -μ - d N ^ (2 / 3) - β u - γ v)`.
On the open positive orthant it is the derivative of `Params.field` (`Params.hasFDerivAt_field`).

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix, proof of Proposition 4 (the matrix `J(S)`); the source prints the entries `∂N₁'/∂K` and `∂N₂'/∂K` as `λᵢ Nᵢ / ((N₁ + N₂) K)` where the derivative is `λᵢ Nᵢ / K` (a derived correction).
