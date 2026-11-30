# Adsorption selectivity

The adsorption selectivity of component $i$ over $j$ is the ratio of their adsorbed loadings divided by the ratio of their bulk fugacities (or bulk mole fractions).

For a mixture in equilibrium with an adsorbent, with adsorbed molar loadings $q_i, q_j > 0$, bulk partial fugacities
$f_i, f_j > 0$ and bulk mole fractions $y_i, y_j > 0$, the fugacity-normalized and composition-normalized adsorption
selectivities are

$$
S^{f}_{ads,ij} = \frac{q_i/q_j}{f_i/f_j}, \qquad S^{y}_{ads,ij} = \frac{q_i/q_j}{y_i/y_j} .
$$

They are equal exactly when $f_i/f_j = y_i/y_j$ and differ otherwise. $S^{y}_{ads,ij} > 1$ means that $q_i/q_j$ exceeds the bulk
composition ratio $y_i/y_j$, so $i$ is enriched relative to $j$ in the adsorbed phase; $S^{f}_{ads,ij} > 1$ means only that
$q_i/q_j$ exceeds the fugacity ratio $f_i/f_j$, which need not imply that enrichment (with $y_i = y_j$, $f_i/f_j = 1/2$ and
$q_i/q_j = 2/3$, $S^{f}_{ads,ij} = 4/3$ while $S^{y}_{ads,ij} = 2/3$). With three or more components, $S^{y}_{ads,ij} > 1$ also
does not imply that the adsorbed mole fraction of $i$ exceeds its bulk mole fraction. In either convention
$S_{ads,ji} = 1/S_{ads,ij}$.

## Context

Graduate level. Selectivity at fixed composition is the headline separation metric reported for porous frameworks.

## Depends on

- [Mole fraction of a component](../../amounts-and-stoichiometry/amount-of-substance-and-molar-mass/mole-fraction.md)

## Proof depends on

None.

## Expansion

The selectivity depends in general on composition and total pressure; in the fugacity convention it is constant for
competitive Langmuir adsorption with equal capacities. The partial fugacities enter only as given positive data, and
no property of fugacity is used; for an ideal-gas bulk they are the partial pressures $y_i\,p$, and then the two
selectivities coincide. For a binary mixture, with adsorbed mole fractions
$x_i = q_i/(q_i + q_j)$, $S^{y}_{ads,ij} > 1$ is equivalent to $x_i > y_i$; with a third component it is not: $y = (0.1, 0.1, 0.8)$
and loadings $(0.2, 0.1, 10)$ give $S^{y}_{ads,12} = 2$ but $x_1 = 0.2/10.3 < 0.1$.

## Sources

- R. Krishna and J. M. van Baten, "How Reliable Is the Ideal Adsorbed Solution Theory for the Estimation of Mixture Separation Selectivities in Microporous Crystalline Adsorbents?", *ACS Omega* 6, 15499–15513 (2021), [doi.org](https://doi.org/10.1021/acsomega.1c02136), Eqn (1), which writes both ratios, $(q_i/q_j)/(f_i/f_j)$ and $(q_i/q_j)/(y_i/y_j)$.
