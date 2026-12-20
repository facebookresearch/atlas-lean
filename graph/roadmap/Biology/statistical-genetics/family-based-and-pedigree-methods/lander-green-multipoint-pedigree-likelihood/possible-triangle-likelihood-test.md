# Restricted likelihood test for affected sib pairs

For each of $N\ge 1$ independent affected sib pairs, let $Y_j$ denote the observed marker data. Given that the sibs share $i\in\{0,1,2\}$ copies identical by descent at the marker, write $w_{ij}$ for the probability of the observed outcome of pair $j$. These conditional probabilities are fixed when varying the sharing law $m$. The sharing count itself need not be observed.

For the [no-linkage law](possible-triangle-at-a-linked-marker.md) $q=(1/4,1/2,1/4)$ and the [possible triangle](possible-triangle-vertices.md) $T$, put

$$
L_N(m)=\prod_{j=1}^{N}\left(\sum_{i=0}^2 m_i w_{ij}\right),\qquad
R_N=\frac{\max_{m\in T} L_N(m)}{L_N(q)}.
$$

Assume $L_N(q)>0$. Holmans' restricted maximum LOD score is $\log_{10} R_N$. The test rejects no linkage when this score exceeds a chosen critical value. On the scale of twice the natural log likelihood ratio the statistic is $D_N=2\log R_N$, where $\log$ denotes the natural logarithm.

## Depends on

- [The possible triangle at a linked marker](possible-triangle-at-a-linked-marker.md)
- [Vertices of the possible triangle](possible-triangle-vertices.md)

## Proof depends on

None.

## Sources

- P. Holmans, [*Asymptotic properties of affected-sib-pair linkage analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1682211/), Am. J. Hum. Genet. 52 (1993), p. 363, marker likelihood and LOD score; pp. 364–366, triangle restriction and Fig. 1; pp. 367 and 372, scaling and Appendix B definition of the statistic.
