# Blackorby-Russell Morishima elasticity theorem

The Morishima elasticity, not the Allen-Uzawa one, measures isoquant curvature and the response of relative input shares to a price change. With at least three inputs, the Morishima elasticities of all input pairs agree exactly when the cost function is of CES or Cobb-Douglas form in prices. Symmetry for all pairs always holds with two inputs, gives these forms with three, and does not give them with four.

**Setting.** Let $C(w,y)$ be a cost function, twice continuously differentiable in $w\in\mathbb{R}^n_{++}$, linearly homogeneous and concave in $w$, with $C>0$ and $C_i>0$. Let $\sigma_{ij}$ and $M_{ij}=s_i(\sigma_{ij}-\sigma_{ii})$ be the Allen-Uzawa and Morishima elasticities.

**Theorem (Blackorby and Russell 1981, 1989).**

1. $M_{ij}=\partial\ln(x_j/x_i)/\partial\ln w_i$, and the log change of the relative share $s_j/s_i$ in response to $w_i$ alone equals $M_{ij}-1$; Allen elasticities without the cost shares do not determine these responses when $n\ge 3$.
2. For $n=2$, $M_{12}=M_{21}=\sigma_{12}$.
3. For $n\ge 3$, all $M_{ij}$ with $i\neq j$ are equal to one another at every $w\in\mathbb{R}^n_{++}$ at output $y$ iff

    $$
    C(w,y)=\Big(\sum_{i=1}^n a_i(y)\,w_i^{r(y)}\Big)^{1/r(y)}\quad\text{or}\quad C(w,y)=A(y)\prod_{i=1}^n w_i^{a_i(y)},
    $$

    with positive coefficients, $\sum_ia_i(y)=1$ in the Cobb-Douglas case, and $r(y)\le1$, $r(y)\neq0$. The case $r=1$ is linear cost.
4. For $n=3$, symmetry $M_{ij}=M_{ji}$ for all $i\neq j$ on $\mathbb{R}^n_{++}$ at output $y$ already implies these forms. For $n=4$ it does not: $C(w,y)=y\bigl((w_1w_2)^{1/4}+(w_3w_4)^{1/4}\bigr)^2$ has $M_{12}=M_{21}=M_{34}=M_{43}=1$ and $M_{ij}=M_{ji}=\tfrac34$ for the other pairs.

## Expansion

- Part (1) follows from $x_j=C_j$ and the definitions of the elasticities; part (2) from the Euler identity $\sum_jw_jC_{ij}=0$.
- For (3), CES unit cost gives $M_{ij}=1-r$ for all distinct pairs, and Cobb-Douglas cost gives $M_{ij}=1$.
- Conversely, equality of all these elasticities yields partial differential equations in $w$ at fixed $y$ whose linearly homogeneous concave solutions are exactly the CES and Cobb-Douglas forms. For $k$ outside the pair $i,j$ the derivative of $\ln(x_j/x_i)$ in $\ln w_k$ is $M_{kj}-M_{ki}=0$, so $x_j/x_i$ and $M_{ij}$ depend on $w_i$ and $w_j$ only. For $n\ge3$ the common value $\sigma$ is therefore constant in $w$, and integration gives $x_j/x_i=(a_j/a_i)(w_i/w_j)^{\sigma}$. Euler's identity $C=\sum_iw_ix_i$ then gives the CES form with $r=1-\sigma$, or the Cobb-Douglas form when $\sigma=1$; concavity gives $\sigma\ge0$.
- For (4) with $n=3$ and $k$ the third input, $M_{ij}-M_{ji}=s_k(\sigma_{ik}-\sigma_{jk})$. Symmetry for all pairs thus makes all cross Allen-Uzawa elasticities equal, and then all Morishima elasticities. The argument for (3) and the four-input example are given here and are not attributed to the sources.

## Depends on

- [Allen-Uzawa and Morishima elasticities](elasticities-of-substitution.md)

## Proof depends on

- [Allen-Uzawa and Morishima elasticities](elasticities-of-substitution.md)

## Sources

- Blackorby and Russell (1981), The Morishima elasticity of substitution; symmetry, constancy, separability, and its relationship to the Hicks and Allen elasticities, Review of Economic Studies 48(1), 147-158: [doi:10.2307/2297127](https://doi.org/10.2307/2297127)
- Blackorby and Russell (1989), American Economic Review 79(4), 882-888 (cited from the original journal).
