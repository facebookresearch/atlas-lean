# Berndt-Christensen separability and Allen elasticities

Separability can be tested through Allen elasticities: a pair of inputs is separable from a third in the cost function iff both have the same Allen elasticity with it, and for constant-returns technologies a group is separable from all other inputs iff these equalities hold.

**Setting.** Let $C(w,y)$ be twice continuously differentiable in $w\in\mathbb{R}^n_{++}$ with $C>0$ and $C_i>0$, and let $\sigma_{ij}=CC_{ij}/(C_iC_j)$.

**Theorem (Berndt and Christensen 1973).**

1. For distinct $i,j,k$,

    $$
    \frac{\partial}{\partial w_k}\left(\frac{C_i}{C_j}\right)=\frac{C_iC_k}{C\,C_j}\,(\sigma_{ik}-\sigma_{jk}),
    $$

    so $C_i/C_j$ is independent of $w_k$ iff $\sigma_{ik}=\sigma_{jk}$.
2. Suppose the technology has constant returns, with linearly homogeneous, strictly increasing, strictly quasiconcave production function $f$ and unit cost $c$. For a group $I$ with $|I|\ge 2$ and complement $J$, $f$ is weakly separable in $x_I$ from $x_J$ iff $\sigma_{ik}=\sigma_{jk}$ for all $i,j\in I$ and $k\in J$, provided the level sets of the group aggregators are connected.

## Expansion

- Part (1) is a direct computation from the quotient rule and the definition of $\sigma_{ij}$.
- Under linear homogeneity, any separable aggregator has marginal rate ratios homogeneous of degree zero in its own group, so it is homothetic.
- Homothetic separability of $f$ in $x_I$ is equivalent to separability of $c$ in $w_I$, and part (1) with the Sono-Leontief test turns the latter into equality of the Allen elasticities.

## Depends on

- [Allen-Uzawa and Morishima elasticities](elasticities-of-substitution.md)
- [Weak and strong separability](weak-separability.md)

## Proof depends on

- [Sono-Leontief separability theorem](sono-leontief-separability.md)
- [Homothetic technology iff separable cost](../production-and-profit-duality/shephard-homothetic-cost-separability.md)

## Sources

- Berndt and Christensen (1973), The internal structure of functional relationships: separability, substitution, and aggregation, Review of Economic Studies 40(3), 403-410: [doi:10.2307/2296459](https://doi.org/10.2307/2296459)
