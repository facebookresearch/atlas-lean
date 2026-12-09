# Epoch factors along a trajectory on which the allele stays absent once absent

For
lineage data $D$, state frequencies `freq` and states $x = (x_0, \dots, x_n)$ such that
`freq (x (j + 1)) > 0` implies `freq (x j) > 0` for every $j < n$,

$$P(C \mid X = x) = \prod_{j < n} \phi_j(x_j, x_{j+1}) \cdot
  P(C^{\mathrm{mix}}_{n+1} \mid C^{\mathrm{mix}}_n, z^{\mathrm{mix}}_n),$$

where $\phi_j(y, z)$ is the product of the derived and ancestral factors of epoch $j$ at
frequency `freq y` if `freq z > 0`, and the mixed factor of epoch $j$ otherwise.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eqs. (1)–(2) (one factor per epoch, the derived and ancestral classes before $i^*$).
