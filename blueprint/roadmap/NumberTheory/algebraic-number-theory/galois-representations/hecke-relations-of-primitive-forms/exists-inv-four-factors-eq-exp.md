# The logarithm of a local Rankin factor

Let `λ, μ ∈ ℂ` and `x ≥ 0` with `|λ|² x < 1` and
`|μ|² x < 1`, and let
`P = (1 - λλ̄x)(1 - λμ̄x)(1 - μλ̄x)(1 - μμ̄x)`. Then `P⁻¹ = exp T` for some real number `T` with
`T ≥ |λ + μ|² x`.

The statement records only this lower bound. In the proof, `T = ∑_{n ≥ 1} (x^n / n) |λ^n + μ^n|²`,
the sum of the four series `-log(1 - e x) = ∑_n (e x)^n / n`, since `∑_e e^n = |λ^n + μ^n|²` over
the four products `e`; its terms are non-negative, and its first term is `|λ + μ|² x`.

The four products `λλ̄, λμ̄, μλ̄, μμ̄` are the eigenvalues of `φ_p ⊗ φ̄_p` for a matrix `φ_p` with
eigenvalues `λ, μ`, so `P⁻¹` is the local factor of Rankin's `L(s)` at `x = p^(-s)`, and
`log P⁻¹ ≥ |Tr φ_p|² p^(-s)` is the inequality behind Rankin's bound.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Démonstration 5.2 (the series `∑_m ∑_p |Tr(φ_p^m)|² p^(-ms) / m`, which has non-negative coefficients and equals `log L(s)`).
