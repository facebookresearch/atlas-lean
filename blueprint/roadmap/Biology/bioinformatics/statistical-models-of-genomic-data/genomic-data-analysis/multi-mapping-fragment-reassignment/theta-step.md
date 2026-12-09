# M-step for the reassignment weights

For finite types `ι`, `κ` and membership weights
`x : ι → κ → ℝ`,

$$\theta_j \leftarrow \frac{\sum_i x_{ij}\, y_i + b_j}{\sum_i y_i + \sum_k b_k},$$

which is `0` when the denominator is `0`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", M-step display for `θ̂_j`.
