# Dudoit–Speed multilocus model for affected sib pairs

Consider $L\ge 1$ unlinked autosomal susceptibility loci with finite nonempty allele sets. At each locus label each parent's two copies as in the [one-locus model](affected-sib-pair-sharing-model.md). Take any joint distribution of the parental mating types across loci. Within a mating type, assign the labels uniformly, independently for each parent and locus. Neither random mating, Hardy–Weinberg equilibrium nor linkage equilibrium is required.

Given the labeled parental genotypes, each array of $L$ four-bit inheritance vectors has probability $16^{-L}$ (G2). Each child has a multilocus genotype of ordered paternal and maternal allele pairs. Given parental genotypes and transmissions, the two affection indicators are independent, each with probability given by the same function $f$ of that child's full genotype, taking values in $[0,1]$ (G1). The parental origin of an allele may matter.

For a focal locus, let $f_{ik,g}$ be the value for paternal allele $i$, maternal allele $k$ and genotype $g$ at all other loci. For alleles $i,j,k,l$ at the focal locus put

$$
\Delta(g)=f_{ik,g}+f_{jl,g}-f_{il,g}-f_{jk,g}.
$$

Condition M2 requires, for **each** focal locus, **every** such quadruple and **every** two background genotypes $g,h$,

$$
\begin{aligned}
(f_{ik,g}-f_{jk,g})(f_{il,h}-f_{jl,h})&\ge 0,\\
(f_{ik,g}-f_{il,g})(f_{jk,h}-f_{jl,h})&\ge 0,\\
\Delta(g)\Delta(h)&\ge 0.
\end{aligned}
$$

## Depends on

- [Affected sib pairs at one susceptibility locus](affected-sib-pair-sharing-model.md)
- [Inheritance vector](inheritance-vector.md)
- [Uniform prior](uniform-prior.md)

## Proof depends on

None.

## Sources

- S. Dudoit and T. P. Speed, [*Triangle constraints for sib-pair identity by descent probabilities under a general multilocus model for disease susceptibility*](https://statistics.berkeley.edu/sites/default/files/tech-reports/527.pdf#page=7), Berkeley Statistics Technical Report 527 (July 1998), §§2.1.1, 2.2–3.1, G1, Table 5, G2 and (1), pp. 7–10; §5, M2a–c, p. 20. Locators refer to this open version of the [1999 chapter](https://doi.org/10.1007/978-1-4757-3103-3_10) (not read; unverified).
- S. Dudoit and T. P. Speed, [*A score test for linkage using identity by descent data from sibships*](https://doi.org/10.1214/aos/1018031264), Ann. Statist. 27 (1999), §2, pp. 947–949, for the inheritance vectors and unlinked-locus setting.
