# No E-step weight off the alignments

If `j ∉ D.aligned i`, then `D.eStep π θ i j = 0`
for all parameters `π` and `θ`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (`x_ij = 0` if `f_i` does not align to `t_j`).
