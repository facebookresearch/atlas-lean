# Hedrick's maximum attainable G_ST and the standardized differentiation measure G'_ST

Given the mean within-population heterozygosity $H_S$ of $k$ subpopulations, the largest possible $G_{ST}$ is $(k-1)(1-H_S)/(k-1+H_S)$, and dividing by it gives a differentiation measure $G'_{ST}$ on $[0,1]$.

Let $k \ge 2$ equally weighted subpopulations have mean within-subpopulation heterozygosity $H_S \in [0,1)$ and total heterozygosity $H_T \gt 0$, and let $G_{ST} = (H_T - H_S)/H_T$.

**Theorem (Hedrick, 2005).** Over all allele-frequency configurations with the given $H_S$,

$$
G_{ST} \le G_{ST,\max} = \frac{(k-1)(1-H_S)}{k-1+H_S},
$$

with equality exactly when the subpopulations share no alleles. Hence $G'_{ST} = G_{ST}/G_{ST,\max} = G_{ST}(k-1+H_S)/\bigl((k-1)(1-H_S)\bigr)$ lies in $[0,1]$ and equals $1$ exactly for completely differentiated subpopulations, whatever the level of within-population variation.

## Depends on

- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)
- [Heterozygosity of a Wright–Fisher state](../../../population-genetics/wright-fisher-markov-chain/heterozygosity.md)

## Proof depends on

- [Wright's hierarchical F-statistics identity](../../wright-s-f-statistics/hierarchical-f-statistics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nei's $G_{ST}$ and the dependence of $H_T$ on how alleles are shared among subpopulations.
2. Maximisation of $H_T$ for fixed $H_S$, attained by disjoint allele sets with $H_T = 1 - (1 - H_S)/k$.
3. Definition of $G'_{ST}$ and its range and equality cases.

## Sources

- [Hedrick, *A standardized genetic differentiation measure*, Evolution (2005)](https://doi.org/10.1111/j.0014-3820.2005.tb01814.x)
