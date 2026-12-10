# Posterior on the number of clusters

For a Poisson rate `r`, a dissimilarity `D`, observed
sequences `x : Fin N → X` and prior hyperparameters `γ`, `a`, `b`, `L`, `U`, the measure
`clusterPosterior r D x γ a b L U` on `ℕ` puts mass `clusterWeight r D x γ a b L U n` on `n + 1`
for each `n`, scaled by the inverse of the total `∑' n, clusterWeight r D x γ a b L U n`, computed
in `[0, ∞]`: a combination of the point masses at the numbers `n + 1`, `n ∈ ℕ`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.2 ("The birth–death process"), doi:10.1093/bioinformatics/btq725.
