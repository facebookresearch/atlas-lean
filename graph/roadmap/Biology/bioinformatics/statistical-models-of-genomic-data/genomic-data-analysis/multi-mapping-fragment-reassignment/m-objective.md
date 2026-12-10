# M-step objective of the reassignment EM

For finite types `ι`, `κ`, membership weights
`x : ι → κ → ℝ` and parameters `π θ : κ → ℝ`,

$$\sum_{i,j} x_{ij}\bigl(\log \pi_j + y_i \log \theta_j\bigr) + \sum_j a_j \log \pi_j
  + \sum_j b_j \log \theta_j,$$

with Lean's convention `Real.log 0 = 0`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (complete-data likelihood) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`, `b_j` of the MAP M-step).
