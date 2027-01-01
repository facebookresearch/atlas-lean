# Integrability of incomplete demand systems

At fixed prices of the omitted goods, a demand system for only some goods has a local quasi-expenditure function exactly when its Slutsky submatrix is symmetric; negative semidefiniteness then makes that function concave in the studied prices, and it measures welfare for changes in those prices.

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

- Necessity, for the differential system in the theorem: differentiate $\partial E/\partial p_i=h_i(p,\pi^0,E)$ in $p_j$. This gives $\partial^2E/\partial p_i\partial p_j=s_{ij}$ at $(p,\pi^0,E)$, so $s$ is symmetric.
- For demand from utility more is needed than maximization. If the full demand for all goods is homogeneous of degree zero in prices and income and satisfies expenditure duality with a twice differentiable cost function, then the studied demands inherit homogeneity in all prices and income, and their Slutsky submatrix is a principal submatrix of the price Hessian of the cost function, which is symmetric and negative semidefinite. Maximization alone allows ties. For example, constant utility rationalizes every demand that exhausts the budget: with one studied and one omitted good and $w(m)=m^3/(1+m^3)$, the demands $m\,w(m)/p$ and $m\,(1-w(m))/\pi$ are not homogeneous, and at $p=\pi=m=1$ one has $s_{11}=-\frac12+\frac12\cdot\frac54=\frac18>0$.
- Sufficiency: symmetry is the Frobenius condition for the system of partial differential equations defining the quasi-expenditure function in p.
- Negativity makes the solution concave in p. LaFrance and Hanemann (1989, Theorem 2) show that then, if the system is also homogeneous of degree zero in all prices and income, it is weakly integrable: near the given prices and income a continuous and increasing preference ordering over the studied goods and the residual expenditure $m-p\cdot h$, quasiconcave in both, generates it. All of this is at the fixed omitted prices $\pi^0$, with the residual expenditure as a composite numeraire; completing the system by demands for the other goods while their relative prices vary needs a further argument.

## Sources

- [Epstein (1982), Integrability of incomplete systems of demand functions, Review of Economic Studies 49](https://doi.org/10.2307/2297365)
- LaFrance and Hanemann (1989), The dual structure of incomplete demand systems, American Journal of Agricultural Economics 71.
