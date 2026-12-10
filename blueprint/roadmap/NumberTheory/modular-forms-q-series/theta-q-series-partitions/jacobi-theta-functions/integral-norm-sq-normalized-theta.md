# The $L^2$ normalization of $F_\tau$

For `τ ∈ 𝔖_g`,
`∫_{[0, 1)^g × [0, 1)^g} |F_τ(τ p + q)|² dp dq = 1`, the cube `[0, 1)^g` standing for the torus
`ℝ^g / ℤ^g`. The proof integrates in `q` (`Siegel.integral_pi_Ico_norm_sq_normalizedTheta`),
unfolds the sum over `ℤ^g` into an integral over `ℝ^g`, and uses
`∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}`
(`Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec`).

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (1) and its proof, p. 396.
