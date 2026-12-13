# Risch-Merikangas comparison of association and linkage power

For a disease locus with modest genotype relative risk, the number of families needed for the transmission/disequilibrium test is far smaller than the number of affected sib pairs needed for linkage, by explicit formulas.

Let a biallelic disease locus have risk-allele frequency $p\in(0,1)$, $q=1-p$, and multiplicative genotype relative risk $\gamma>1$ per allele; let affected sib-pair linkage use the mean IBD test at a fully informative marker with no recombination, and let association use the TDT at the disease locus itself (or a marker in complete linkage disequilibrium with it), both at the same significance level and power.

**Theorem (Risch and Merikangas, 1996).** Under the hypotheses above the expected IBD sharing of affected sib pairs and the transmission probability from heterozygous parents are

$$
Y=\frac{1+w}{2+w},\quad w=\frac{pq(\gamma-1)^2}{(p\gamma+q)^2};\qquad h=\frac{\gamma}{1+\gamma},
$$

The required numbers of affected sib pairs and of informative (heterozygous-parent) transmissions are inversely proportional to $(Y-\tfrac12)^2$ and $(h-\tfrac12)^2$ respectively, so association needs far fewer families when $\gamma$ is small; a marker merely linked but in linkage equilibrium with the disease allele gives $h=\tfrac12$ and no TDT power.

## Depends on

None.

## Proof depends on

- [Validity of the one-sided TDT](../../family-based-and-pedigree-methods/transmission-disequilibrium-test/is-valid-pvalue-tdt-pvalue.md)
- [Holmans' possible triangle for affected sib pairs](../../family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/holmans-possible-triangle-for-affected-sib-pair-ibd-sharing.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiplicative genotype relative-risk model.
2. ASP IBD sharing and TDT transmission probabilities.
3. Required sample sizes and their comparison.

## Sources

- [N. Risch and K. Merikangas, *The future of genetic studies of complex human diseases*, Science 273 (1996), 1516-1517](https://doi.org/10.1126/science.273.5281.1516)
