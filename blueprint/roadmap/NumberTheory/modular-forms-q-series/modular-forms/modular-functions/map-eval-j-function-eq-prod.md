# The modular polynomial of prime level as a product over cosets

Let `ℓ` be a prime and
`Φ_ℓ ∈ ℤ[X][Y]` the polynomial of modular polynomial data of level `ℓ`
(`ModularCurve.ModularPolynomialData`: monic of degree `ℓ + 1` in `Y`, with
`Φ_ℓ(j_q(q), j_q(q^ℓ)) = 0` for the `q`-expansion `j_q` of `j`; unique for prime `ℓ` by
`ModularCurve.ModularPolynomialData.eq_of_prime`). Then for every `τ` in the upper half-plane,
with `j = E₄³/Δ` (`WLight.jFunction`),

`Φ_ℓ(j(τ), Y) = (Y − j(ℓτ)) ∏_{0 ≤ b < ℓ} (Y − j((τ + b)/ℓ))`

as polynomials in `Y` over `ℂ`, where `ℓτ` is `ModularForm.heckeDiagMatrix ℓ • τ` and
`(τ + b)/ℓ` is `ModularForm.heckeUpperMatrix ℓ b • τ`.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, proof of Theorem 19.17, pp. 8–9.
