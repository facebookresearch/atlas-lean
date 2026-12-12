# Thompson's likelihood estimation of pairwise relationships

For two individuals genotyped at independent loci, the likelihood of the IBD coefficients is a product of linear functions, hence log-concave on the simplex, so maximum likelihood estimation of relationship is a convex problem.

Let two individuals be genotyped at independent loci $l=1,\dots,L$ with known allele frequencies, let $P_l(k)$ be the probability of their genotype pair at locus $l$ given $k\in\{0,1,2\}$ alleles IBD, and let $(\kappa_0,\kappa_1,\kappa_2)$ lie in the simplex.

**Theorem (Thompson, 1975).** Under the hypotheses above the likelihood

$$
L(\kappa)=\prod_{l=1}^{L}\bigl(\kappa_0P_l(0)+\kappa_1P_l(1)+\kappa_2P_l(2)\bigr)
$$

is log-concave on the simplex, so its maximizers form a convex set computable by convex optimization, and classification compares likelihoods at standard relationship values.

## Depends on

None.

## Proof depends on

- [Genotype law of two relatives sharing alleles identical by descent](../../family-based-and-pedigree-methods/risch-recurrence-risk-ratios-for-multilocus-trai/ibd-pair-law.md)
- [Malécot's identity-by-descent model](../../../quantitative-genetics/genomic-relationship-matrices/ibdmodel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Genotype-pair probabilities given IBD state.
2. Linearity and log-concavity of the likelihood.
3. Constrained MLE and relationship classification.

## Sources

- [E. A. Thompson, *The estimation of pairwise relationships*, Annals of Human Genetics 39 (1975), 173-188](https://doi.org/10.1111/j.1469-1809.1975.tb00120.x)
