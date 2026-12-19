# Probability of an unphased genotype under random mating

Let $h$ be a probability vector on the haplotypes $H=\{0,1\}^L$ for
$L\ge 1$ biallelic loci. Under Hardy–Weinberg proportions at the
haplotype level, a diploid individual receives two independent
haplotypes of law $h$. For any $g\in\{0,1,2\}^L$, the probability
$P_h(g)$ that their coordinatewise sum is $g$ satisfies

$$
P_h(g)=\sum_{J=(b,c)\in\mathcal C(g)} w_J h_b h_c,
$$

where $\mathcal C(g)$ lists the compatible pairs once each and $w_J$
counts their orders. The formula allows zero frequencies.

## Depends on

- [Haplotype](../../../../Biology/population-genetics/selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/selection-recombination-equation/haplotype.md)
- [Compatible haplotype pairs for an unphased genotype](compatible-haplotype-pairs.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Iid Genotype](../../../../Biology/population-genetics/hardy-weinberg-law/iid-genotype.md)

## Proof depends on

- [Iid Genotype apply](../../../../Biology/population-genetics/hardy-weinberg-law/iid-genotype-apply.md)

## Background

- [Hardy–Weinberg proportions](../../../../Biology/population-genetics/hardy-weinberg-law/offspring-apply.md)

## Sources

- Y. Yang et al., [*Efficiency of single-nucleotide polymorphism haplotype estimation from pooled DNA*](https://pmc.ncbi.nlm.nih.gov/articles/PMC165857/), PNAS 100 (2003), 7225–7230, Methods, configuration weights and EM Algorithm, observed-data likelihood and the product defining $h(J)$, with $K=1$ and one individual.
