# Covariance between inbred relatives via condensed identity coefficients

For relatives who may be inbred, the genetic covariance is a linear combination of five variance components with coefficients given by Jacquard's condensed identity coefficients, reducing to the classical form without inbreeding.

Let a single locus (or unlinked loci without epistasis) have additive variance $\sigma_A^2$, dominance variance $\sigma_D^2$, covariance $D_1$ of additive effects with homozygous dominance deviations, variance $D_2$ of homozygous dominance deviations and squared inbreeding depression $H^\ast$, and let relatives $x,y$ have condensed identity coefficients $\Delta_1,\dots,\Delta_9$ and inbreeding coefficients $F_x,F_y$.

**Theorem (Harris, 1964).** Under the hypotheses above

$$
\operatorname{Cov}(G_x,G_y)=2\Theta_{xy}\sigma_A^2+\Delta_7\sigma_D^2+(4\Delta_1+\Delta_3+\Delta_5)D_1+\Delta_1D_2+(\Delta_1+\Delta_2-F_xF_y)H^\ast,
$$

where $2\Theta_{xy}=2\Delta_1+\Delta_3+\Delta_5+\Delta_7+\tfrac12\Delta_8$; with $F_x=F_y=0$ it reduces to $2\Theta_{xy}\sigma_A^2+\Delta_7\sigma_D^2$.

## Depends on

None.

## Proof depends on

- [Wright's path formula for kinship](../../pedigree-kinship-and-inbreeding/kinship-eq-sum-paths.md)
- [Genetic covariance of relatives in Cockerham form](../../covariance-between-relatives/cov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Jacquard's condensed identity states.
2. Genotypic values of inbred individuals and extra components.
3. Covariance formula and outbred reduction.

## Sources

- [D. L. Harris, *Genotypic covariances between inbred relatives*, Genetics 50 (1964), 1319-1348](https://doi.org/10.1093/genetics/50.6.1319)
