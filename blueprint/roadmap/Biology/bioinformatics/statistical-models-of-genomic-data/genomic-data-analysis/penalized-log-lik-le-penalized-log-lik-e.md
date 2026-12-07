# EM ascent for the penalized log-likelihood

If `π` and `θ` are probability vectors and
`D.penalizedLik π θ > 0`, then
`D.penalizedLogLik π θ ≤ D.penalizedLogLik (D.emStep (π, θ)).1 (D.emStep (π, θ)).2`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", the EM iteration of the E-step and M-step displays.
