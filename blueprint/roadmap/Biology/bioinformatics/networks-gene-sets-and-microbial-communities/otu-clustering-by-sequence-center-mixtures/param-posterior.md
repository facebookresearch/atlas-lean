# Posterior given the number of clusters

For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a number of clusters `n + 1` and prior hyperparameters `γ`, `a`, `b`, `L`, `U`,
`paramPosterior D x n γ a b L U` is the prior `prior N n γ a b L U` weighted by the density
`θ ↦ ENNReal.ofReal (likelihood D x θ)` and scaled by `(evidence D x n γ a b L U)⁻¹`, computed in
`[0, ∞]`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
