# From penetrances to the affected-pair sharing probabilities

In the [single-locus model](affected-sib-pair-sharing-model.md), allow any law $q$ of the randomly labeled parental alleles $g$ and any penetrance function $f$. Assume the event $B$ that both sibs are affected has positive probability. For each of the sixteen inheritance vectors $x$ put

$$
w(x)=\sum_{g\in A^4} q(g) f(G_1(g,x)) f(G_2(g,x)).
$$

Then the three probabilities of sharing $i$ copies identical by descent among affected pairs are

$$
z_i=\frac{\sum_{x:J(x)=i} w(x)}{\sum_x w(x)},\qquad i=0,1,2.
$$

Indeed, conditioning on the parental alleles gives the two penetrance factors. Every transmission vector has the same prior mass $1/16$, which cancels on conditioning on $B$.

## Depends on

- [Affected sib pairs at one susceptibility locus](affected-sib-pair-sharing-model.md)

## Proof depends on

- [Uniform prior](uniform-prior.md)

## Sources

- S. Dudoit and T. P. Speed, [*Triangle constraints for sib-pair identity by descent probabilities under a general multilocus model for disease susceptibility*](https://statistics.berkeley.edu/sites/default/files/tech-reports/527.pdf#page=10), Berkeley Statistics Technical Report 527 (July 1998), §3.1, (1) and the following product formula, p. 10; §4, pp. 12–14, including Table 6. Locators refer to this open version of the [1999 chapter](https://doi.org/10.1007/978-1-4757-3103-3_10) (not read; unverified).
- N. Risch, [*Linkage strategies for genetically complex traits. II. The power of affected relative pairs*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1684989/), Am. J. Hum. Genet. 46 (1990), p. 230, (1)–(3), for conditioning on both relatives being affected at zero recombination.
