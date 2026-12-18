# Lacy's founder equivalents and founder genome equivalents in managed pedigrees

In a pedigreed population, founder genome equivalents $f_g = 1/(2\,\overline{mk})$ summarise retained founder diversity, never exceed founder equivalents, and give gene diversity $1 - \overline{mk}$.

Consider a pedigreed population descending from $F$ founders, and let $p_i$ be the expected proportion of the population's genes descending from founder $i$, with $\sum_i p_i = 1$. Let $\overline{mk}$ be the mean kinship of the living population, averaged over all ordered pairs of individuals including each individual with itself, and assume founders are unrelated and non-inbred.

**Theorem (Lacy, 1989).** The founder equivalents $f_e = 1/\sum_i p_i^2$ and the founder genome equivalents $f_g = 1/(2\,\overline{mk})$ satisfy

$$
f_g \le f_e \le F, \qquad \mathrm{GD} = 1 - \overline{mk} = 1 - \frac{1}{2f_g},
$$

where $\mathrm{GD}$ is the expected gene diversity retained relative to the founders. The difference between $f_e$ and $f_g$ measures the random loss of founder alleles through the pedigree, so management minimising mean kinship maximises retained gene diversity.

## Depends on

- [Weighted Mean Kinship](../../population-genetics/inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship.md)
- [Kinship coefficient by Malécot's recursion](../../quantitative-genetics/pedigree-kinship-and-inbreeding/kinship.md)

## Proof depends on

- [Self-kinship equals $(1 + F_i)/2$](../../quantitative-genetics/genomic-relationship-matrices/kinship-self.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Founder contributions computed from the pedigree and the definition of founder equivalents.
2. Allele retention through the pedigree, founder genome equivalents and their relation to mean kinship.
3. Inequalities $f_g \le f_e \le F$ and the gene-diversity identity.

## Sources

- [Lacy, *Analysis of founder representation in pedigrees: Founder equivalents and founder genome equivalents*, Zoo Biology (1989)](https://doi.org/10.1002/zoo.1430080203)
