# Multiproduct cost concepts

Multiproduct cost theory classifies a cost function by how it behaves under splitting production across firms, scaling along rays and mixing product lines. These concepts underlie natural monopoly tests and contestable market theory.

**Setting.** Let $C:\mathbb{R}^m_+\to\mathbb{R}_+$ be a multiproduct cost function at fixed input prices, with $C(0)=0$. For $S\subseteq N=\{1,\dots,m\}$ write $y_S$ for the vector agreeing with $y$ on $S$ and zero off $S$.

**Definition (multiproduct cost concepts).**

- **Subadditivity at $y$:** for all $k\ge 2$ and all nonzero $y^1,\dots,y^k\in\mathbb{R}^m_+$ with $\sum_j y^j=y$,

    $$
    C(y)<\sum_{j=1}^k C(y^j).
    $$

- **Economies of scope** for a nontrivial partition $\{S,N\setminus S\}$ at $y$: $C(y_S)+C(y_{N\setminus S})>C(y)$.
- **Ray average cost** along $y\neq 0$: $RAC(t)=C(ty)/t$ for $t>0$; declining ray average cost means $RAC$ is nonincreasing in $t$.
- **Transray convexity** along a hyperplane $H=\{y\ge 0:w\cdot y=w_0\}$ with $w\ge 0$, $w_0>0$: $C$ restricted to $H$ is convex.
- **Weak cost complementarity** on the box $[0,y]$: $C$ is twice differentiable there and $\partial^2C/\partial y_i\partial y_j\le 0$ for all $i\neq j$.
- **Degree of scale economies** at $y\neq 0$ with $C$ differentiable: $S(y)=C(y)/\sum_i y_i\,\partial C/\partial y_i(y)$, defined when the denominator is positive.

**Conventions.** With fixed costs one writes $C(y)=F\cdot\mathbf 1[y\neq 0]+c(y)$ with $F\ge 0$, $c(0)=0$, and smoothness requirements apply to $c$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Panzar and Willig (1977), Economies of scale in multi-output production, Quarterly Journal of Economics 91(3), 481-493: [doi:10.2307/1885979](https://doi.org/10.2307/1885979)
- Chambers, Chung and Fare (1998), Profit, directional distance functions, and Nerlovian efficiency, Journal of Optimization Theory and Applications 98(2), 351-364 (related duality background): [doi:10.1023/a:1022637501082](https://doi.org/10.1023/a:1022637501082)
