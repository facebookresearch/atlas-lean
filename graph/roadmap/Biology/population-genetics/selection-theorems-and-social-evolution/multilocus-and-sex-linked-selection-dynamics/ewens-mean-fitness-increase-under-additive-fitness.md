# Ewens's theorem: mean fitness increases when fitnesses are additive across loci

In two-locus selection with recombination, mean fitness can decrease when fitnesses are epistatic, but Ewens proved that if genotypic fitnesses are additive across loci then mean fitness never decreases along any trajectory.

Let two loci with arbitrary numbers of alleles evolve in discrete generations under viability selection followed by recombination with fraction $r \in [0, 1/2]$ and random union of gametes, and let genotypic fitness be additive across loci, $w = a_{ij} + b_{kl} > 0$, with $a_{ij}$ depending only on the first-locus genotype and $b_{kl}$ only on the second.

**Theorem (Ewens, 1969).** Under the hypotheses above, mean fitness depends only on the marginal allele frequencies, and for every initial gamete distribution

$$
\bar w(t+1) \ge \bar w(t) \qquad \text{for all } t \ge 0.
$$

Equality holds whenever the marginal allele frequencies do not change, which need not mean that the full state is at equilibrium: with all fitnesses equal, $r > 0$ and $D \ne 0$, mean fitness is constant while the disequilibrium is multiplied by $1 - r$ each generation.

## Depends on

- [Diploid two-locus viability selection followed by meiosis](../natural-selection-fisher-s-theorem-and-the-price/two-locus-viability-selection-with-recombination.md)

## Proof depends on

- [Diploid two-locus viability selection followed by meiosis](../natural-selection-fisher-s-theorem-and-the-price/two-locus-viability-selection-with-recombination.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-locus selection–recombination recursion with additive fitness.
2. Dependence of mean fitness on marginal allele frequencies only.
3. Monotonicity of mean fitness and the equality case.

## Sources

- [W. J. Ewens, *Mean fitness increases when fitnesses are additive*, Nature 221 (1969), 1076](https://doi.org/10.1038/2211076a0)
