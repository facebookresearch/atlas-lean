# The injectivity diameter of a reduced period matrix

Let `g ≥ 1` and let `Ω = X + iY` be
a point of Siegel's fundamental domain `𝔉_g` (`Siegel.fundamentalDomain`, conditions S. 1–S. 3),
with `X = Re Ω` and `Y = Im Ω` real, so that `Y` and `Y⁻¹` are positive definite. For
`m, n ∈ ℤ^g` put
`N(m, n) = ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n`
and let `ρ(Ω) = inf_{(m, n) ≠ (0, 0)} √N(m, n)` be the infimum over the nonzero pairs. With
`λ₁(Y⁻¹) = min_{m ∈ ℤ^g ∖ {0}} √(ᵗm Y⁻¹ m)` the first minimum of `ℤ^g` for the norm of
`Y⁻¹`, whose square is `Matrix.PosDef.succMin` at the index `0`,

$$\min\Bigl(\rho(\Omega), \sqrt{\frac{\pi}{3g}}\Bigr) = \min\Bigl(\lambda_1(Y^{-1}),
\sqrt{\frac{\pi}{3g}}\Bigr).$$

**Background.** In Autissier's proof, `T_A = ℂ^g` and `Γ_A = ℤ^g + Ω ℤ^g`, and `N(m, n)` is the
value `H(γ, γ) = ᵗγ̄ Y⁻¹ γ` at `γ = m + Ω n` of the Riemann form `H(z, z') = ᵗz̄ Y⁻¹ z'` of the
principal polarization. There the injectivity diameter `ρ(A; L)` is defined as the minimum of
`√H(γ, γ)` over the nonzero periods `γ`, the quantity that `ρ(Ω)` writes as an infimum.

**Proof sketch.** For `n = 0` and `m ≠ 0`, `N(m, 0) = ᵗm Y⁻¹ m ≥ λ₁(Y⁻¹)²`, and a minimal vector
`m` of `Y⁻¹` gives `ρ(Ω) ≤ λ₁(Y⁻¹)`. For `n ≠ 0` and `g ≥ 2`,
`N(m, n) ≥ ᵗn Y n ≥ √3/2 ≥ π/(3g)`. Here `ᵗn Y n ≥ Y_{0,0}` because `Y` is reduced in the sense of
Minkowski (`Siegel.SiegelS3.isMinkowskiReduced`, `Matrix.IsMinkowskiReduced.diag_le_succMin`),
and `Y_{0,0} ≥ √3/2` (`Siegel.sqrt_three_div_two_le_im_zero_zero`). In the remaining genus-one
case `n ≠ 0`, `N(m, n) = |m + n τ|² / Y ≥ 1 / Y ≥ λ₁(Y⁻¹)²`, as `|τ| ≥ 1`
(`Siegel.one_le_normSq_of_siegelS1`) and `|Re τ| ≤ 1/2`.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, Lemme 3.2 and its proof, p. 6, with the bound `λ₁(Y)² ≥ √3/2` of p. 5 and the definition of the injectivity diameter in §3.1, p. 4.
