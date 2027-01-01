# Economic price and quantity indexes

Economic indexes measure price and quantity change through a preference ordering rather than a fixed basket. The Konüs index compares minimum costs of a fixed utility level, the Malmquist index compares radial distances to a fixed indifference surface, and exactness links them to bilateral formulas.

**Setting.** Let $u:\mathbb{R}^N_+\to\mathbb{R}$ be continuous and nondecreasing, with expenditure function $e(v,p)=\inf\{p\cdot q: q\in\mathbb{R}^N_+,\ u(q)\ge v\}$ for $p\in\mathbb{R}^N_{++}$. Let $U^\circ$ be the set of attained utility levels $v$ with $v>u(0)$; for $v\in U^\circ$ and $p\gg 0$ one has $0<e(v,p)<\infty$.

**Definition (Konüs price index).** For $p^0,p^1\in\mathbb{R}^N_{++}$ and reference level $v\in U^\circ$,

$$
P_K(p^0,p^1;v)=\frac{e(v,p^1)}{e(v,p^0)}.
$$

**Definition (Malmquist quantity index).** Assume moreover that $u(\lambda q)\to\sup u$ as $\lambda\to\infty$ for every $q\in\mathbb{R}^N_{++}$. For $v\in U^\circ$ and $q\in\mathbb{R}^N_{++}$ the distance function $D(v,q)=\sup\{\delta>0: u(q/\delta)\ge v\}$ is positive and finite, and

$$
Q_M(q^0,q^1;v)=\frac{D(v,q^1)}{D(v,q^0)}.
$$

**Definition (exact and superlative indexes).** Let $C\subseteq\mathbb{R}^N_{++}$ be an open cone and $f:C\to\mathbb{R}_{++}$ linearly homogeneous with unit cost function $c(p)=\inf\{p\cdot q: q\in C,\ f(q)\ge 1\}$. A bilateral quantity index $Q(p^0,p^1,q^0,q^1)$ is exact for $f$ if $Q=f(q^1)/f(q^0)$ whenever each $q^t\in C$ maximizes $f$ over $\{q\in C: p^t\cdot q\le p^t\cdot q^t\}$; a price index $P$ is exact for $f$ if $P=c(p^1)/c(p^0)$ under the same condition. An index is superlative if it is exact for some $f$ belonging to a flexible family, meaning one able to match the value, gradient and Hessian of any positive, twice continuously differentiable linearly homogeneous function at any point of $\mathbb{R}^N_{++}$, by a member defined on some open cone around that point.

## Depends on

- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Bilateral index number formulas](bilateral-index-formulas.md)
- [Shephard distance functions](../../../producer-theory/production-duality-and-efficiency/production-and-profit-duality/shephard-distance-functions.md)

## Proof depends on

None.

## Sources

- [Konüs (1939), The Problem of the True Index of the Cost of Living, Econometrica 7, 10–29](https://doi.org/10.2307/1906997)
- [Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4, 115–145](https://doi.org/10.1016/0304-4076(76)90009-9)
