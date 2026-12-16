# The forward recursion computes the likelihood

For lineage data $D$, state frequencies
`freq` and a trajectory chain $c$ along which the allele stays absent once absent,
$P(C \mid s) = \sum_y \mathrm{init}(y)\, f_0(y)$ over the $n + 1$ epochs (the source's Eq. (6)
has no factor $\mathrm{init}(y)$, as its $f_0$ starts from the oldest epoch).

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (9) and "Marginalizing the hidden allele frequency states", and S1 Text, Section 1.3, Eqs. (4)–(6).
