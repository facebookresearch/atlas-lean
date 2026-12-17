# Symmetric Dirichlet prior on the weights

For `k = n + 1` clusters and a concentration `γ`,
`weightPrior n γ` is the Dirichlet law `Dir(γ, …, γ)`, that is `dirichletMeasure (fun _ => γ)` on
`Fin (n + 1) → ℝ`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
