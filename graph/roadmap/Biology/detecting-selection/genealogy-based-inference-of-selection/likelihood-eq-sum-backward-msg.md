# The backward recursion computes the likelihood

For lineage data $D$, state frequencies
`freq` and a trajectory chain $c$ along which the allele stays absent once absent,
$P(C \mid s) = \sum_y b_n(y)\, P(C^{\mathrm{mix}}_{n+1} \mid C^{\mathrm{mix}}_n,
z^{\mathrm{mix}}_n)$ over the $n + 1$ epochs.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (9) and "Marginalizing the hidden allele frequency states", and S1 Text, Section 1.3, Eqs. (1)–(3).
