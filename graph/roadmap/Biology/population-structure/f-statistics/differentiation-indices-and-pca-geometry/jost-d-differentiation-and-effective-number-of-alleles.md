# Jost's theorem that G_ST is bounded by within-population heterozygosity and his true differentiation measure D

Nei's $G_{ST}$ cannot exceed one minus the mean within-population heterozygosity, so it vanishes for highly polymorphic loci; Jost's $D$, built from effective numbers of alleles, ranges over $[0,1]$ independently of within-population diversity.

Let $n \ge 2$ subpopulations of equal weight have allele frequencies $p_{ij}$ (allele $i$, subpopulation $j$), let $\bar p_i = n^{-1}\sum_j p_{ij}$, $H_S = n^{-1}\sum_j\bigl(1 - \sum_i p_{ij}^2\bigr)$ and $H_T = 1 - \sum_i \bar p_i^2$, and assume $0 \lt H_S \lt 1$. Define $G_{ST} = (H_T - H_S)/H_T$.

**Theorem (Jost, 2008).** Always $H_S \le H_T \le 1$ and $G_{ST} \le 1 - H_S$. With

$$
D = \frac{H_T - H_S}{1 - H_S}\cdot\frac{n}{n-1},
$$

one has $0 \le D \le 1$, with $D = 0$ if and only if all subpopulations have the same allele frequencies and $D = 1$ if and only if no allele is shared between subpopulations. $D$ arises from the multiplicative partition of the effective number of alleles $1/(1 - H_T)$ into within- and between-subpopulation components and is not bounded by within-population heterozygosity.

## Depends on

- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)
- [Heterozygosity of a Wright–Fisher state](../../../population-genetics/wright-fisher-markov-chain/heterozygosity.md)

## Proof depends on

- [Wahlund identity](../patterson-s-f-statistics/wahlund.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Heterozygosity, effective numbers of alleles (Hill numbers of order two) and the additive and multiplicative diversity partitions.
2. The bound $G_{ST} \le 1 - H_S$ from monotonicity of $1 - H_S/H_T$ in $H_T$.
3. Definition of $D$ from the multiplicative partition and proof of its range and equality cases.

## Sources

- [Jost, *GST and its relatives do not measure differentiation*, Molecular Ecology (2008)](https://doi.org/10.1111/j.1365-294X.2008.03887.x)
