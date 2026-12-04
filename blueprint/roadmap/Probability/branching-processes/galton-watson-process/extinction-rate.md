# Extinction Rate

The slope `γ = φ'(q)` of the offspring generating function `φ = pgf id ν` at the extinction
probability `q = extinctionProb ν` (Bürger 2026, eq. (3.1)), as `deriv`. For an offspring law
`ν` with `0 < q < 1` it is the derivative there (`hasDerivAt_pgf`), it lies in `(0, 1)`
(`extinctionRate_mem_Ioo`), and it is the limit of the ratios `(q - P⁽ⁿ⁺¹⁾) / (q - P⁽ⁿ⁾)` of the
distances to `q` of the probabilities `P⁽ⁿ⁾ = P(Z_n = 0)` of extinction by generation `n`
(`tendsto_extinctionRate`).
