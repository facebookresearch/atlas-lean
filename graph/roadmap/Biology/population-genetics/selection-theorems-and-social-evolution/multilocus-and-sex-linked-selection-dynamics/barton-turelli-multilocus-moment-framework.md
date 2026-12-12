# Barton–Turelli multilocus framework for selection on many loci

Barton and Turelli describe a multilocus population by allele frequencies and associations among sets of loci, and derive exact recursions for how selection and recombination change these quantities for any number of loci.

Let a population carry $n$ diallelic loci with allele frequencies $p_i \in [0,1]$, let $X_i \in \{0,1\}$ indicate the focal allele at locus $i$ and define for each set $U$ of loci the central association $D_U = \mathbb{E}\big[\prod_{i \in U}(X_i - p_i)\big]$; let fitness $W$ be an arbitrary nonnegative function of genotype with mean $\bar W > 0$, and let recombination act through a given distribution of crossover patterns.

**Theorem (Barton and Turelli, 1991).** Under the hypotheses above, selection changes allele frequencies by $\Delta p_i = \operatorname{Cov}(W, X_i)/\bar W$, and the associations after selection, measured about the new frequencies $p_i^{*} = p_i + \Delta p_i$, are exactly

$$
D_U^{*} = \frac{\mathbb{E}\big[W\prod_{i \in U}(X_i - p_i^{*})\big]}{\bar W},
$$

while recombination maps each association linearly to sums of products of lower-order associations according to the crossover distribution; together these give closed recursions for arbitrary multilocus selection. Standardized associations $D_U/\prod_{i\in U}\sqrt{p_iq_i}$ can be used only when all $p_i \in (0,1)$, and must be rescaled by the post-selection variances.

## Depends on

- [Price equation](../natural-selection-fisher-s-theorem-and-the-price/price.md)

## Proof depends on

- [Price equation](../natural-selection-fisher-s-theorem-and-the-price/price.md)
- [Linkage disequilibrium after one generation of recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Central associations among sets of loci.
2. Exact selection rule via the Price covariance.
3. Recombination of associations and the resulting closed recursions.

## Sources

- [N. H. Barton and M. Turelli, *Natural and sexual selection on many loci*, Genetics 127 (1991), 229–255](https://doi.org/10.1093/genetics/127.1.229)
