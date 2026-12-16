# Evidence for `n + 1` clusters

For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a number of clusters `n + 1` and prior hyperparameters `γ`, `a`, `b`, `L`, `U`,
`evidence D x n γ a b L U` is the integral of `ENNReal.ofReal (likelihood D x θ)` over the joint
prior `prior N n γ a b L U`, in `[0, ∞]`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
