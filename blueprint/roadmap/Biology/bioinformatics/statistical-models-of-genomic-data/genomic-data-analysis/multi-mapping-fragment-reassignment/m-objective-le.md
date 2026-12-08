# The M-step maximizes the M-step objective

If `x i j ≥ 0` for every `i`, `j`,
`∑ j, x i j = 1` for every `i`, and `π`, `θ` are probability vectors with `π j > 0` and
`θ j > 0` for every `j`, then
`D.mObjective x π θ ≤ D.mObjective x (D.piStep x) (D.thetaStep x)`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", M-step display for the MAP estimates.
