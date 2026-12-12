# Rosenberg-Li-Ward-Pritchard informativeness of genetic markers for ancestry inference

The informativeness of a locus for ancestry inference, defined as the mutual information between allele and population of origin, lies between $0$ and $\log K$ and vanishes exactly when allele frequencies are equal across populations.

Let $K \ge 2$ populations have frequencies $p_{ij}$ of allele $j$ at a locus, with population of origin $Q$ uniformly distributed on $\{1,\dots,K\}$ and allele $J$ drawn from population $Q$; let $\bar p_j = K^{-1}\sum_i p_{ij}$ and use the convention $0\log 0 = 0$.

**Theorem (Rosenberg, Li, Ward and Pritchard, 2003).** The informativeness for assignment

$$
I_n = \sum_j\Bigl(-\bar p_j\log\bar p_j + \frac1K\sum_{i=1}^{K}p_{ij}\log p_{ij}\Bigr)
$$

equals the mutual information $I(J;Q)$. Hence $0 \le I_n \le \log K$, with $I_n = 0$ if and only if $p_{ij}$ does not depend on $i$, and $I_n = \log K$ if and only if the populations have disjoint allele sets. The source relates $I_n$ to the expected log-likelihood ratio for assigning an individual and compares it with $F_{ST}$ and with the optimal rate of correct assignment.

## Depends on

- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)
- [Wahlund identity](../patterson-s-f-statistics/wahlund.md)

## Proof depends on

- [The real projection of mutual information is nonnegative](../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/finite-mutual-information-nonneg.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Uniform prior on population of origin and the joint law of allele and population.
2. Identification of $I_n$ with mutual information and its bounds and equality cases.
3. Relation to assignment accuracy and comparison with $F_{ST}$ and other indices.

## Sources

- [Rosenberg, Li, Ward and Pritchard, *Informativeness of Genetic Markers for Inference of Ancestry*, The American Journal of Human Genetics (2003)](https://doi.org/10.1086/380416)
