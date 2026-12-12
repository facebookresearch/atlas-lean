# Read-count law of a weighted genome mixture

Fix finite nonempty sets of genome types and reference intervals. A copy-number profile gives a nonnegative integer $c_{jh}$ for the number of copies of interval $j$ in genome $h$, and a strictly positive sampling weight $w_j$ for every interval. Let $\mu_h\ge 0$ be cell fractions with $\sum_h\mu_h=1$, and assume that the mixed weighted copy total

$$
T=\sum_h\mu_h\sum_j w_jc_{jh}
$$

is positive.

A physical read origin is a triple $(h,j,l)$, where $h$ is a genome type, $j$ is an interval and $l$ selects one of its $c_{jh}$ copies. Give each such copy probability mass

$$
\frac{\mu_h w_j}{T}.
$$

For a natural number $N$, take $N$ independent read origins with this law and count how many project to each interval. The **read-count law** is the pushforward of the product law through this histogram map; it is a measure on vectors $r$ of nonnegative integer interval counts. The definition includes $N=0$ and permits genome columns or individual intervals of zero copy number, provided $T>0$.

## Remarks

Related results have pages of their own.

- The [interval-probability formula](../../../read-depth-mixtures/interval-prob-eq-weight-and-normalize.md) states that projecting one physical-copy draw gives the weighted and normalized mean copy vector.
- The [multinomial-law theorem](../../../read-depth-mixtures/count-law-eq-multinomial.md) states that the histogram law above is multinomial for every $N$.
- Equal interval probabilities imply equal count laws: [Equal interval probabilities give equal whole count laws](../../../read-depth-mixtures/count-law-eq-of-interval-prob-eq.md) states that two profiles with the same interval probabilities have the same count law for every $N$.
- The [attainable-probability theorem](../../../read-depth-mixtures/attainable-eq-convex-hull.md) identifies the probabilities attainable for a fixed profile with the convex hull of its normalized positive-total columns, corresponding to Theorem 1 and the convex reparametrization in the source.
- The source optimises over a union of feasible hulls, one for each admissible count matrix (Materials and Methods, “A coordinate transformation”, Equation 6).

## Expansion

For fixed $N$ the independent origin draws yield multinomial counts, with the probability of interval $j$ proportional to $w_j$ times its mean copy count $\sum_h\mu_hc_{jh}$. That different mixtures can have the same interval probabilities is why tumour purity and ploidy cannot be resolved from depth alone without extra constraints such as a copy-number cap or an expected ploidy.

## Sources

- L. Oesper, A. Mahmoody and B. J. Raphael, *THetA: inferring intra-tumor heterogeneity from high-throughput DNA sequencing data*, Genome Biology 14 (2013), R80, Materials and Methods, Theorem 1 and Additional file 1, Sections D and G, <https://doi.org/10.1186/gb-2013-14-7-r80>, PMCID PMC4054893.
