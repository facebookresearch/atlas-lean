# Complete-data likelihood of the reassignment model

For finite types `ι`, `κ`, parameters
`π θ : κ → ℝ` and membership weights `x : ι → κ → ℝ`,

$$L(\pi, \theta \mid x) = \prod_i \prod_j \bigl(\pi_j\, \theta_j^{\,y_i}\, q_{ij}\bigr)^{x_{ij}},$$

with real powers and Lean's convention `0 ^ 0 = 1`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", complete-data likelihood display.
