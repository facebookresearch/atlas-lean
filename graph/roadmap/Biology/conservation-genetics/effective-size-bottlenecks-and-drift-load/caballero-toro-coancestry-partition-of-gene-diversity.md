# Caballero and Toro's coancestry partition of gene diversity in subdivided conserved populations

The total gene diversity of a set of subpopulations, one minus the global mean coancestry, splits exactly into mean within-subpopulation diversity plus the mean Nei minimum distance between subpopulations.

Let $n \ge 2$ equally weighted subpopulations have mean coancestries $f_{ij}$ between individuals of subpopulations $i$ and $j$, computed from pedigrees or molecular data, with $f_{ii}$ the mean coancestry within subpopulation $i$ including self-coancestry. Define $\mathrm{GD}_T = 1 - n^{-2}\sum_{i,j}f_{ij}$, $\mathrm{GD}_{WS} = 1 - n^{-1}\sum_i f_{ii}$ and the Nei minimum distances $D_{ij} = \tfrac12(f_{ii} + f_{jj}) - f_{ij}$.

**Theorem (Caballero and Toro, 2002).** The total gene diversity decomposes exactly as

$$
\mathrm{GD}_T = \mathrm{GD}_{WS} + \frac{1}{n^2}\sum_{i,j=1}^{n} D_{ij},
$$

and within-subpopulation diversity further splits into within-individual and between-individual components through self-coancestries. This coancestry-based partition holds for both genealogical and molecular coancestries and provides the criterion for choosing contributions of subpopulations and individuals in conservation programmes.

## Depends on

- [Weighted Mean Kinship](../../population-genetics/inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship.md)
- [Kinship coefficient by Malécot's recursion](../../quantitative-genetics/pedigree-kinship-and-inbreeding/kinship.md)

## Proof depends on

- [Self-kinship equals $(1 + F_i)/2$](../../quantitative-genetics/genomic-relationship-matrices/kinship-self.md)
- [Heterozygosity of a Wright–Fisher state](../../population-genetics/wright-fisher-markov-chain/heterozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Coancestry matrices within and between subpopulations and gene diversity as one minus mean coancestry.
2. Algebraic identity $n^{-1}\sum_i f_{ii} - n^{-2}\sum_{i,j}f_{ij} = n^{-2}\sum_{i,j}D_{ij}$.
3. Further partition through self-coancestries and use in management decisions.

## Sources

- [Caballero and Toro, *Analysis of genetic diversity for the management of conserved subdivided populations*, Conservation Genetics (2002)](https://doi.org/10.1023/A:1019956205473)
