# Integrability of incomplete demand systems

A demand system for only some goods is locally consistent with utility maximization exactly when it is homogeneous and its Slutsky submatrix is symmetric and negative semidefinite; a quasi-expenditure function then measures welfare.

**Setting.** Split goods into $k\ge1$ studied goods with prices $p\in\mathbb{R}^k_{++}$ and $n-k\ge1$ other goods with prices $\pi\in\mathbb{R}^{n-k}_{++}$. An incomplete demand system is a $C^1$ map $h(p,\pi,m)\in\mathbb{R}^k_{++}$ with $p\cdot h<m$. Its Slutsky submatrix is

$$
s_{ij}=\frac{\partial h_i}{\partial p_j}+h_j\frac{\partial h_i}{\partial m},\qquad i,j=1,\dots,k .
$$

**Theorem (fixed omitted prices).** Fix $\pi=\pi^0$, and treat the residual expenditure $m-p\cdot h$ as expenditure on a composite numeraire. On a neighborhood in $(p,m)$, symmetry of the observed Slutsky submatrix is the integrability condition for a local quasi-expenditure function $E$ satisfying $\partial E/\partial p=h(p,\pi^0,E)$. Its Hessian in $p$ equals that submatrix evaluated at $(p,\pi^0,E)$, so negative semidefiniteness makes $E$ locally concave in $p$. This integrability statement does not cover changes in omitted relative prices.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)

## Proof depends on

- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)

## Expansion

- Necessity: the Slutsky submatrix of a utility-generated demand is a principal submatrix of a symmetric negative semidefinite matrix, and homogeneity is inherited.
- Sufficiency: symmetry is the Frobenius condition for the system of partial differential equations defining the quasi-expenditure function in p.
- Negativity makes the solution concave in p, and homogeneity lets one complete the system with demands for the other goods derived from a utility.

## Sources

- [Epstein (1982), Integrability of incomplete systems of demand functions, Review of Economic Studies 49](https://doi.org/10.2307/2297365)
- LaFrance and Hanemann (1989), The dual structure of incomplete demand systems, American Journal of Agricultural Economics 71.
