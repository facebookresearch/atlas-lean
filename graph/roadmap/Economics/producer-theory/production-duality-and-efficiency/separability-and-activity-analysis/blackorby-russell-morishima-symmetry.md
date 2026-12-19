# Blackorby-Russell Morishima elasticity theorem

The Morishima elasticity, not the Allen-Uzawa one, measures isoquant curvature and the response of relative input shares to a price change. Morishima elasticities are symmetric for all input pairs exactly when the cost function is of CES form in prices.

**Setting.** Let $C(w,y)$ be a cost function, twice continuously differentiable in $w\in\mathbb{R}^n_{++}$, linearly homogeneous and concave in $w$, with $C>0$ and $C_i>0$. Let $\sigma_{ij}$ and $M_{ij}=s_i(\sigma_{ij}-\sigma_{ii})$ be the Allen-Uzawa and Morishima elasticities.

**Theorem (Blackorby and Russell 1981, 1989).**

1. $M_{ij}=\partial\ln(x_j/x_i)/\partial\ln w_i$, and the log change of the relative share $s_j/s_i$ in response to $w_i$ alone equals $M_{ij}-1$; Allen elasticities alone do not determine these responses when $n\ge 3$.
2. For $n=2$, $M_{12}=M_{21}=\sigma_{12}$.
3. For $n\ge 3$, $M_{ij}=M_{ji}$ for all $i\neq j$ on $\mathbb{R}^n_{++}$ at output $y$ iff

    $$
    C(w,y)=\Big(\sum_{i=1}^n a_i(y)\,w_i^{r(y)}\Big)^{1/r(y)}\quad\text{or}\quad C(w,y)=A(y)\prod_{i=1}^n w_i^{a_i(y)},
    $$

    with positive coefficients, $\sum_ia_i(y)=1$ in the Cobb-Douglas case, and $r(y)\le1$, $r(y)\neq0$. The case $r=1$ is linear cost.

## Expansion

- Part (1) follows from $x_j=C_j$ and the definitions of the elasticities; part (2) from the Euler identity $\sum_jw_jC_{ij}=0$.
- For (3), CES unit cost gives $M_{ij}=1-r$ for all distinct pairs, which is symmetric.
- Conversely, symmetry for all pairs yields partial differential equations in $w$ at fixed $y$ whose linearly homogeneous concave solutions are exactly the CES and Cobb-Douglas forms.

## Depends on

- [Allen-Uzawa and Morishima elasticities](elasticities-of-substitution.md)

## Proof depends on

- [Allen-Uzawa and Morishima elasticities](elasticities-of-substitution.md)

## Sources

- Blackorby and Russell (1981), The Morishima elasticity of substitution; symmetry, constancy, separability, and its relationship to the Hicks and Allen elasticities, Review of Economic Studies 48(1), 147-158: [doi:10.2307/2297127](https://doi.org/10.2307/2297127)
- Blackorby and Russell (1989), American Economic Review 79(4), 882-888 (cited from the original journal).
