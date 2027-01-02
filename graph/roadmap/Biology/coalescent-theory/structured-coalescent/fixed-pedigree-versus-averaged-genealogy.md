# Genealogies within a fixed pedigree

Wakeley, King, Low and Ramachandran (2012) treat the population pedigree of a diploid biparental population as fixed and model gene genealogies as the percolation of genetic lineages through it by Mendelian inheritance: a lineage in an individual traces to its mother or its father with probability $1/2$ each, independently; two lineages that trace to the same individual coalesce with probability $1/2$; and two distinct lineages in one individual trace one to each parent. The standard derivation of the coalescent instead averages over random reproduction, through the pair coalescence probability $E[\nu_1(\nu_1 - 1)]/(N - 1)$ of a Cannings model (their equation (1)). Conditional on a fixed pedigree the two laws differ. For a pair of individuals whose family trees first share a single common ancestor in generation $g$, reached from each of them through a single line of descent, as when each has $2^g$ distinct ancestors in generation $g$, the coalescence probability in that generation is

$$\frac{1}{2^{2g+1}},$$

the product of $2^{-g}$ for each lineage to reach that ancestor and $1/2$ for them to coalesce there (equation (2)); and for samples that contain no sibs, first cousins or second cousins, coalescence is impossible in the first three generations. By analysis and simulations on Wright–Fisher pedigrees and on pedigrees built from family data, the differences from the standard coalescent are confined to roughly the most recent $\log_2 N$ generations, and the standard coalescent is often hard to reject statistically.

## Depends on

- [Finite pedigrees with ordered parents](../../quantitative-genetics/pedigree-kinship-and-inbreeding/pedigree.md)
- [Mendelian choices of parental gene copies](../../quantitative-genetics/pedigree-kinship-and-inbreeding/coins.md)
- [Independence of a family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Ancestral paths to a given ancestor](../../quantitative-genetics/pedigree-kinship-and-inbreeding/paths-to.md)
- [Regular conditional distribution as a probability kernel](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Cannings model of a haploid population](../multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Offspring numbers $\nu_i$ of a parent map](../multiple-merger-coalescents/cannings-models/offspring.md)
- [Coalescence probability of a Cannings model](../multiple-merger-coalescents/cannings-models/coal-prob.md)
- [Finite-dimensional distributions of Kingman's coalescent](../multiple-merger-coalescents/kingman-limit-of-cannings-models/kingman-fdd.md)

## Proof depends on

- [Independence of events determined by disjoint blocks of coordinates](../../../Probability/foundations/independence-and-zero-one-laws/product-blocks/pi-inter-eq-mul-of-depends-on.md)
- [Cannings pair coalescence probability in terms of the second offspring factorial moment](../multiple-merger-coalescents/kingman-limit-of-cannings-models/coal-prob-eq-pair-coalescence.md)
- [Equality of offspring factorial moments across parents](../multiple-merger-coalescents/kingman-limit-of-cannings-models/factorial-moment-eq.md)

## Expansion

1. The conditional law of a sample genealogy under Mendelian transmission of one gene copy per parent in a fixed pedigree, and the dependence between unlinked loci induced by averaging over a shared pedigree.
2. The coalescence probability in the first generation $g$ with common pedigree ancestors: $2^{-(2g+1)}$ for a single ancestor reached by one path from each individual, $k_Ak_B/2^{2g+1}$ for $k_A$ and $k_B$ paths to that ancestor from the two individuals, and the sum of these contributions for several common ancestors. Zero probability of coalescence in the first three generations for samples with no sibs, first cousins or second cousins.
3. The law of the genealogy averaged over random Wright–Fisher pedigrees and its Kingman limit. Differences between the conditional and averaged coalescence-time laws in explicit small pedigrees of sibs, cousins and unrelated pairs.

## Sources

- J. Wakeley, L. King, B. S. Low and S. Ramachandran, Gene genealogies within a fixed pedigree, and the robustness of Kingman's coalescent, Genetics 190 (2012), 1433–1445, abstract, Introduction (equation (1)), the description of the simulation model, and equation (2). <https://doi.org/10.1534/genetics.111.135574>
