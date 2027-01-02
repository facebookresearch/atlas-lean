# Allen-Uzawa and Morishima elasticities

Elasticities of substitution quantify how factor proportions respond to factor price changes. The Allen-Uzawa elasticity normalizes cross-price derivatives of the cost function; the Morishima elasticity measures the response of an input ratio to a single price change.

**Setting.** Let $C(w,y)$ be a cost function, twice continuously differentiable in $w\in\mathbb{R}^n_{++}$ at fixed output $y$, with $C>0$ and $C_i=\partial C/\partial w_i>0$ for all $i$. Write $C_{ij}=\partial^2C/\partial w_i\partial w_j$, cost shares $s_i=w_iC_i/C$, and conditional demands $x_i=C_i$ (Shephard's lemma).

**Definition (Allen-Uzawa elasticity).** For inputs $i,j$,

$$
\sigma_{ij}=\frac{C\,C_{ij}}{C_i\,C_j}.
$$

**Definition (Morishima elasticity).** With $\varepsilon_{ji}=\partial\ln x_j/\partial\ln w_i=w_iC_{ji}/C_j$, for $i\neq j$,

$$
M_{ij}=\varepsilon_{ji}-\varepsilon_{ii}=s_i(\sigma_{ij}-\sigma_{ii}).
$$

**Conventions.**

- $\sigma_{ij}=\sigma_{ji}$ by symmetry of $C_{ij}$, while $M_{ij}$ need not equal $M_{ji}$.
- $M_{ij}=\partial\ln(x_j/x_i)/\partial\ln w_i$, the log response of the ratio $x_j/x_i$ when only $w_i$ moves.
- For two inputs and $C$ linearly homogeneous in $w$, $M_{12}=M_{21}=\sigma_{12}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Blackorby and Russell (1981), The Morishima elasticity of substitution; symmetry, constancy, separability, and its relationship to the Hicks and Allen elasticities, Review of Economic Studies 48(1), 147-158: [doi:10.2307/2297127](https://doi.org/10.2307/2297127)
- Uzawa (1962), Production functions with constant elasticities of substitution, Review of Economic Studies 29(4), 291-299: [doi:10.2307/2296305](https://doi.org/10.2307/2296305)
- Leontief (1936), Composite commodities and the problem of index numbers, Econometrica 4(1), 39-59 (background on aggregation): [doi:10.2307/1907120](https://doi.org/10.2307/1907120)
