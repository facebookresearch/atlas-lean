# Uzawa-McFadden constant elasticity impossibility

With three or more inputs, constant partial elasticities of substitution are very restrictive: constant Allen-Uzawa elasticities force a Cobb-Douglas aggregate of CES groups, and if all of them are equal the technology is CES or Cobb-Douglas.

**Setting.** Let $n\ge 3$ and $f:\mathbb{R}^n_{++}\to(0,\infty)$ be twice continuously differentiable, positively linearly homogeneous, strictly increasing and strictly quasiconcave, with unit cost $c(w)$ and Allen-Uzawa elasticities $\sigma_{ij}=c\,c_{ij}/(c_ic_j)$.

**Theorem (Uzawa 1962; McFadden 1963).**

1. If $\sigma_{ij}$ is constant on $\mathbb{R}^n_{++}$ for every $i\neq j$, then there is a partition $N_1,\dots,N_S$ of the inputs, weights $\nu_s>0$ with $\sum_s\nu_s=1$, and constants such that

    $$
    f(x)=\prod_{s=1}^S f_s(x^{(s)})^{\nu_s},\qquad f_s(x^{(s)})=\Big(\sum_{i\in N_s}\alpha_ix_i^{-\rho_s}\Big)^{-1/\rho_s},
    $$

    with $\alpha_i>0$, $\rho_s>-1$, $\rho_s\neq 0$, and $f_s(x^{(s)})=x_i$ when $N_s=\{i\}$; then for distinct $i,j$ in $N_s$ the aggregate Allen–Uzawa elasticity is $1+\bigl(1/(1+\rho_s)-1\bigr)/\nu_s$, while $\sigma_{ij}=1$ across groups.
2. If all $\sigma_{ij}$ equal a common constant $\sigma>0$, then $f$ is CES with elasticity $\sigma$, or Cobb-Douglas when $\sigma=1$.
3. If the direct partial elasticities of substitution are constant for all pairs, they are equal, and $f$ is CES or Cobb-Douglas.

## Expansion

- Translate constancy of $\sigma_{ij}$ into a system of partial differential equations for $c$.
- Show that the relation $\sigma_{ij}\neq 1$ is an equivalence relation on inputs with equal values within classes, which gives the partition.
- Integrate within classes to CES unit costs and across classes to a Cobb-Douglas aggregate, then pass to the dual production function; McFadden's direct-elasticity result follows by a similar integration.

## Depends on

- [Allen-Uzawa and Morishima elasticities](elasticities-of-substitution.md)

## Proof depends on

- [Arrow-Chenery-Minhas-Solow CES characterization](../production-and-profit-duality/acms-ces-characterization.md)

## Sources

- Uzawa (1962), Production functions with constant elasticities of substitution, Review of Economic Studies 29(4), 291-299: [doi:10.2307/2296305](https://doi.org/10.2307/2296305)
- McFadden (1963), Constant elasticity of substitution production functions, Review of Economic Studies 30(2), 73-83 (cited from the original journal).
