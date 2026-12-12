# The complete-data likelihood marginalizes to the observed-data likelihood

For all
parameters `π` and `θ`, summing `D.completeLik π θ` over the hard assignments `g : ι → κ`, with
`x i j = 1` if `g i = j` and `x i j = 0` otherwise, gives `∏ i, D.fragmentLik π θ i`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", the likelihood displays and the complete-data likelihood display.
