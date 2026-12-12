# Continuity in time with values in `H¹(Ω)`

For `y : ℝ → ℝ³ → ℝ`,
`IsH1ContinuousOn Ω T y` holds when `y` is continuous from `[0, T]` into `L²(Ω)`
(`IsL2ContinuousOn`) and there is `Dy : Fin 3 → ℝ → ℝ³ → ℝ` such that, for each coordinate `i`,
`Dy i t` is a weak partial derivative `∂ᵢ(y t)` on `Ω` (`IsWeakPartialDerivOn`) for every
`t ∈ [0, T]` and `Dy i` is continuous from `[0, T]` into `L²(Ω)`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) (the factor `C⁰([0, T]; V)`, with `V = H¹(Ω)` from (1.10)).
