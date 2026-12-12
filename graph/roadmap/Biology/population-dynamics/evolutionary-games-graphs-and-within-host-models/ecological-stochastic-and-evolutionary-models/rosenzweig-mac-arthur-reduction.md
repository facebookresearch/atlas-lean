# Reduction of the additional-food predator–pest model to the Rosenzweig–MacArthur model

Let `δ̂ = δ - β ξ / (1 + α ξ) > 0`, `δ < β` and `x* = (1 + α ξ) δ̂ / (β - δ) < γ`, so that the
positive coexistence equilibrium is `(x*, y*)` with `y* = (1 - x* / γ) (1 + α ξ + x*)`, and let
`γ ≤ 1 + α ξ + 2 x*`. Consider the Rosenzweig–MacArthur model for a prey `S` and a predator `P`,
`S' = r S (1 - S / K) - (m / Y) P S / (a + S)`, `P' = P (m S / (a + S) - D₀)`, with prey growth
rate `r = 1`, carrying capacity `K = γ`, maximal rate and yield `m = Y = β - δ + δ̂`,
half-saturation constant `a = 1 + α ξ` and death rate `D₀ = δ̂`, all positive. Then:

1. its vector field agrees with that of the additional-food model at every state whose pest
   density exceeds `-(1 + α ξ)`;
2. `m > D₀` and `λ < K ≤ a + 2 λ`, where `λ = a / (m / D₀ - 1) = x*`;
3. its coexistence equilibrium `(λ, (r Y / m) (1 - λ / K) (a + λ))` is `(x*, y*)`;
4. if every solution of this Rosenzweig–MacArthur model with positive initial densities converges
   to its coexistence equilibrium, as case (ii) listed by Cheng states under the conditions of
   part 2, then every solution of the additional-food model on `[0, ∞)` with positive initial
   densities converges to `(x*, y*)`.

The threshold `γ < (1 + α ξ) (β + δ̂) / (β - δ̂)` of Verma, Banerjee and Parshad implies
`γ ≤ 1 + α ξ + 2 x*` (`coexistence_isLocallyExponentiallyStable`).

## Sources

- derived here. Verma, Banerjee and Parshad compare the model with Rosenzweig–MacArthur models that bound its predator equation (Math. Methods Appl. Sci. 49 (2026), numbering of arXiv:2310.17003v2 (the version read): Section 2.3, systems (2.5)–(2.6) and (2.10)–(2.11)); case (ii) is listed, among the results of Hsu, Hubbell and Waltman, in K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math. Anal. 12 (1981) 541–548, §1, pp. 541–542.
