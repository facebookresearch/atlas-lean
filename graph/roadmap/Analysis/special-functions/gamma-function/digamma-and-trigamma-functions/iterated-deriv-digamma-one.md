# The polygamma values at `1`

For every natural number `n ≥ 1`,

$$\psi^{(n)}(1) = (-1)^{n+1}\, n!\, \zeta(n + 1),$$

where `ψ = Γ'/Γ` is the digamma function and `ζ` is the Riemann zeta function. With Mathlib's
`Complex.digamma_one` (`ψ(1) = -γ`) this gives every derivative of `ψ` at `1`.
