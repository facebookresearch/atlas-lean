# Weak spatial partial derivatives on a cylinder

`Df : Fin n → ℝⁿ × ℝ → ℝ` are weak spatial
partial derivatives of `f : ℝⁿ × ℝ → ℝ` on `Q = Ω × (0, T)` if `f ∈ L²(Q)`, every `Dᵢf ∈ L²(Q)`,
and for every `i < n` and every space-time test function `ψ` supported in `Q`,
`∫_Q f(z) Dψ(z)(eᵢ, 0) dz = -∫_Q Dᵢf(z) ψ(z) dz`, with `eᵢ = EuclideanSpace.single i 1`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.2) (the factor `L^∞(0, T; V)` of `Z`) and Definition 2.1 (the gradients in (2.8) and (2.10)).
