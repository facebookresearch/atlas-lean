# EM ascent for the penalized likelihood

If `π` and `θ` are probability vectors, then
`D.penalizedLik π θ ≤ D.penalizedLik (D.emStep (π, θ)).1 (D.emStep (π, θ)).2`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", the EM iteration of the E-step and M-step displays.
