# Penalized log-likelihood of the reassignment model

For finite types `ι`, `κ` and
parameters `π θ : κ → ℝ`,

$$\ell(\pi, \theta) = \sum_i \log \sum_j \pi_j\, \theta_j^{\,y_i}\, q_{ij} + \sum_j a_j \log \pi_j
  + \sum_j b_j \log \theta_j,$$

with Lean's convention `Real.log 0 = 0`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (likelihood displays) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`, `b_j`).
