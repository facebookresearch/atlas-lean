# Summing the latent count out

For `φ > 0`, `μ ≥ 0` and every count `y`, the joint masses of
the pairs `(x, z)` with `x (1 - z) = y` (`observe`) sum to the observed mass `P(Y = y)`. At `y = 0`
these are the biological zero `(0, false)`, the dropped zero `(0, true)` and the dropouts
`(x, true)` of positive counts; at `y > 0` only the retained count `(y, false)`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
