# Geanakoplos-Polemarchakis disaggregation of excess demand

Locally at a price, the value and Jacobian of market excess demand are unrestricted except by Walras' law and homogeneity, once there are as many consumers as goods.

**Setting.** Fix $\ell\ge 2$ and $\bar p\in\mathbb{R}^\ell_{++}$. For a $C^1$ excess demand write $(Dz)_{kj}=\partial z_k/\partial p_j$. Differentiating Walras' law and homogeneity of degree zero gives, at every $p$,

$$
z(p)^\top+p^\top Dz(p)=0,\qquad Dz(p)\,p=0 .
$$

**Theorem (Geanakoplos and Polemarchakis 1980).** Let $\bar z\in\mathbb{R}^\ell$ and $M\in\mathbb{R}^{\ell\times\ell}$ satisfy

$$
\bar p\cdot\bar z=0,\qquad \bar z^\top+\bar p^\top M=0,\qquad M\bar p=0 .
$$

Then there is an exchange economy with $n\ge\ell$ consumers having smooth, strictly monotone, strictly convex preferences and positive endowments whose aggregate excess demand $z$ is $C^1$ near $\bar p$ with $z(\bar p)=\bar z$ and $Dz(\bar p)=M$.

**Remarks.** With $n$ consumers, $Dz$ equals a sum of symmetric Slutsky matrices, negative semidefinite, plus a matrix of rank at most $n$ from income effects; this is why the number of consumers matters.

## Depends on

- [Walras' law: exhausted budgets give excess demand of value zero](../../dot-product-excess-demand-eq-zero.md)

## Proof depends on

None.

## Expansion

- Write $M$ as a sum of individual Slutsky matrices plus income-effect terms $-\partial_w x^h\,(x^h-\omega^h)^\top$ matching the constraints.
- Choose individual net trades summing to $\bar z$ and income derivatives so that the rank-one terms absorb the non-symmetric part of $M$.
- Construct smooth local utilities with prescribed demand, Slutsky matrix and income derivative at $\bar p$.

## Sources

- [Geanakoplos, J. and Polemarchakis, H. (1980). On the Disaggregation of Excess Demand Functions. Econometrica 48, 315-331.](https://doi.org/10.2307/1911099)
